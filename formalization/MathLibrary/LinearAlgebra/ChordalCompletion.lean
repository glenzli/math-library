import MathLibrary.LinearAlgebra.LeastSquares
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Chordal graphs and positive semidefinite completion

The graph specifies the known off-diagonal coordinates of a real symmetric
partial matrix. Gram gluing along a simplicial neighborhood allows a singular
shared block and controls the dimension of the completion.
-/

open scoped BigOperators InnerProductSpace Matrix MatrixOrder
open Matrix Module WithLp
open MathLibrary.LinearAlgebra.LeastSquares

namespace MathLibrary.LinearAlgebra.ChordalCompletion

section Graph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A vertex is simplicial relative to the vertices still in the graph if its
remaining neighbors form a clique. -/
def SimplicialIn (s : Finset V) (v : V) : Prop := G.IsClique {w | w ∈ s ∧ G.Adj v w}

/-- Read constructors in reverse to remove a simplicial vertex at a time. -/
inductive HasPerfectElimination : Finset V → Prop
  | empty : HasPerfectElimination ∅
  | insert {s : Finset V} {v : V} : HasPerfectElimination s →
      v ∉ s → SimplicialIn G s v → HasPerfectElimination (insert v s)

/-- The induced graph on `s` has no chordless cycle of length at least four. -/
def ChordalOn (s : Finset V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G.induce (s : Set V))

/-- A completion preserves every diagonal entry and every specified edge entry. -/
def Completes (A X : Matrix V V ℝ) : Prop := ∀ i j, (i = j ∨ G.Adj i j) → X i j = A i j

private theorem cycle_adj_iff_indices {k : ℕ} (hk : 4 ≤ k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = k) ∨ (j.val = 0 ∧ i.val + 1 = k) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hi := i.isLt
  have hj := j.isLt
  have h₁ := Fin.intCast_val_sub_eq_sub_add_ite i j
  have h₂ := Fin.intCast_val_sub_eq_sub_add_ite j i
  split at h₁ <;> split at h₂ <;> simp only [Fin.le_def] at * <;> omega

private theorem cycle_vertex_neighbors {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    ∃ j l : Fin k, j ≠ l ∧ (SimpleGraph.cycleGraph k).Adj i j ∧
      (SimpleGraph.cycleGraph k).Adj i l ∧ ¬(SimpleGraph.cycleGraph k).Adj j l := by
  have hi := i.isLt
  by_cases hzero : i.val = 0
  · refine ⟨⟨k - 1, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp only [ne_eq, Fin.ext_iff, cycle_adj_iff_indices hk]
    exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hzero, by omega⟩)), Or.inl (by omega), by omega⟩
  · by_cases hlast : i.val + 1 = k
    · refine ⟨⟨i.val - 1, by omega⟩, ⟨0, by omega⟩, ?_⟩
      simp only [ne_eq, Fin.ext_iff, cycle_adj_iff_indices hk]
      exact ⟨by omega, Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inr ⟨True.intro, hlast⟩)), by omega⟩
    · refine ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩, ?_⟩
      simp only [ne_eq, Fin.ext_iff, cycle_adj_iff_indices hk]
      exact ⟨by omega, Or.inr (Or.inl (by omega)), Or.inl True.intro, by omega⟩

omit [DecidableEq V] in
private theorem chordalOn_mono {s t : Finset V} (h : ChordalOn G s) (ht : t ⊆ s) : ChordalOn G t := by
  intro k hk
  exact ⟨fun f => (h k hk).false ((G.induceHomOfLE (show (t : Set V) ⊆ s from ht)).comp f)⟩

/-- An induced long cycle rules out a perfect elimination order. -/
theorem chordalOn_of_perfect_elimination {s : Finset V} (h : HasPerfectElimination G s) : ChordalOn G s := by
  induction h with
  | empty =>
      intro k hk
      refine ⟨fun f => ?_⟩
      have hm := (f ⟨0, by omega⟩).prop
      simp at hm
  | @insert s v h hv hcl ih =>
      intro k hk
      refine ⟨fun f => ?_⟩
      by_cases hhit : ∃ i, (f i).val = v
      · obtain ⟨i, hi⟩ := hhit
        obtain ⟨j, l, hjl, hj, hl, hnl⟩ := cycle_vertex_neighbors hk i
        have hmem (a : Fin k) (ha : (SimpleGraph.cycleGraph k).Adj i a) :
            (f a).val ∈ s ∧ G.Adj v (f a).val := by
          have hAdj : G.Adj (f i).val (f a).val := f.map_adj_iff.mpr ha
          rw [hi] at hAdj
          have hval : (f a).val ∈ insert v s := (f a).prop
          exact ⟨(Finset.mem_insert.mp hval).resolve_left (G.ne_of_adj hAdj.symm), hAdj⟩
        have hne : (f j).val ≠ (f l).val := fun he => hjl (f.injective (Subtype.ext he))
        exact hnl (f.map_adj_iff.mp (hcl (hmem _ hj) (hmem _ hl) hne))
      · have hmem (a : Fin k) : (f a).val ∈ s :=
          (Finset.mem_insert.mp (f a).prop).resolve_left (fun h' => hhit ⟨a, h'⟩)
        let e : SimpleGraph.cycleGraph k ↪g G.induce (s : Set V) :=
          { toFun := fun a => ⟨(f a).val, hmem a⟩
            inj' := fun _ _ he => f.injective (Subtype.ext (congrArg (fun a : (s : Set V) => a.val) he))
            map_rel_iff' := f.map_adj_iff }
        exact (ih k hk).false e

private def ReachableInside (s : Set V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ a ∈ p.support, a ∈ s

omit [DecidableEq V] in
private theorem ReachableInside.left_mem {s : Set V} {u v : V} (h : ReachableInside G s u v) : u ∈ s := by
  obtain ⟨p, hp⟩ := h
  exact hp _ p.start_mem_support

omit [DecidableEq V] in
private theorem ReachableInside.right_mem {s : Set V} {u v : V} (h : ReachableInside G s u v) : v ∈ s := by
  obtain ⟨p, hp⟩ := h
  exact hp _ p.end_mem_support

omit [DecidableEq V] in
private theorem ReachableInside.refl {s : Set V} {u : V} (hu : u ∈ s) : ReachableInside G s u u :=
  ⟨.nil, by simpa⟩

omit [DecidableEq V] in
private theorem ReachableInside.symm {s : Set V} {u v : V} (h : ReachableInside G s u v) : ReachableInside G s v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun a ha => hp a (by simpa using ha)⟩

omit [DecidableEq V] in
private theorem ReachableInside.trans {s : Set V} {u v w : V}
    (h₁ : ReachableInside G s u v) (h₂ : ReachableInside G s v w) : ReachableInside G s u w := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  exact ⟨p.append q, fun a ha => ((p.mem_support_append_iff q).mp ha).elim (hp a) (hq a)⟩

omit [DecidableEq V] in
private theorem ReachableInside.of_adj {s : Set V} {u v : V} (hu : u ∈ s) (hv : v ∈ s) (h : G.Adj u v) :
    ReachableInside G s u v := by
  refine ⟨h.toWalk, ?_⟩
  intro a ha
  have : a = u ∨ a = v := by simpa using ha
  rcases this with rfl | rfl <;> assumption

omit [DecidableEq V] in
private theorem ReachableInside.mono {s t : Set V} {u v : V} (h : ReachableInside G s u v) (hst : s ⊆ t) :
    ReachableInside G t u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun a ha => hst (hp a ha)⟩

omit [DecidableEq V] in
private theorem ReachableInside.middle {s : Set V} {u v : V} (p : G.Walk u v)
    (h : ∀ a ∈ p.support, a ∈ s) {w : V} (hw : w ∈ p.support) : ReachableInside G s u w := by
  classical
  exact ⟨p.takeUntil w hw, fun a ha => h a (p.support_takeUntil_subset hw ha)⟩

private theorem neighbor_in_reachable_region {s : Set V} {a u : V}
    (ha : a ∉ s) (h : ReachableInside G (insert a s) u a) (hu : u ∈ s) :
    ∃ v, ReachableInside G s u v ∧ G.Adj v a := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact (ha hu).elim
  | @cons x y a e p ih =>
      by_cases he : y = a
      · exact ⟨x, ReachableInside.refl G hu, he ▸ e⟩
      · have hy : y ∈ s := (Set.mem_insert_iff.mp (hp y (p.support_subset_support_cons e p.start_mem_support))).resolve_left he
        obtain ⟨v, hv, hva⟩ := ih ha hy (fun z hz => hp z (p.support_subset_support_cons e hz))
        exact ⟨v, (ReachableInside.of_adj G hu hy e).trans G hv, hva⟩

private structure ChordlessPath (U : Set V) (a b : V) where
  length : ℕ
  vertex : Fin (length + 1) → V
  injective : Function.Injective vertex
  first : vertex 0 = a
  last : vertex (Fin.last length) = b
  inside : ∀ i, vertex i ∈ U
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

omit [DecidableEq V] in
private theorem exists_chordless_path {U : Set V} {a b : V} (h : ReachableInside G U a b) :
    Nonempty (ChordlessPath G U a b) := by
  classical
  let P (n : ℕ) := ∃ p : G.Walk a b, (∀ w ∈ p.support, w ∈ U) ∧ p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, plen⟩ := Nat.find_spec hex
  have hmin (q : G.Walk a b) (hq : ∀ w ∈ q.support, w ∈ U) : p.length ≤ q.length :=
    plen ▸ Nat.find_min' hex ⟨q, hq, rfl⟩
  have ht (i : ℕ) (w : V) (hw : w ∈ (p.take i).support) : w ∈ U := by
    rw [p.take_support_eq_support_take_succ] at hw
    exact hp _ (List.mem_of_mem_take hw)
  have hd (i : ℕ) (w : V) (hw : w ∈ (p.drop i).support) : w ∈ U := by
    rw [p.drop_support_eq_support_drop_min] at hw
    exact hp _ (List.mem_of_mem_drop hw)
  have hInj : Function.Injective (fun i : Fin (p.length + 1) => p.getVert i.val) := by
    suffices hne : ∀ i j : Fin (p.length + 1), i < j → p.getVert i.val ≠ p.getVert j.val by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun hj => hne j i hj eq.symm) (le_of_not_gt fun hi => hne i j hi eq)
    intro i j hij eq
    let q := (p.take i.val).append ((p.drop j.val).copy eq.symm rfl)
    have hq (w : V) (hw : w ∈ q.support) : w ∈ U := by
      dsimp only [q] at hw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy] at hw
      exact hw.elim (ht i.val _) (hd j.val _)
    have hl := hmin q hq
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.drop_length, min_eq_left (show i.val ≤ p.length by omega)] at hl
    omega
  have hconsecutive (i j : Fin (p.length + 1)) (hi : i < j) (he : G.Adj (p.getVert i.val) (p.getVert j.val)) :
      i.val + 1 = j.val := by
    let q := (p.take i.val).append (he.toWalk.append (p.drop j.val))
    have hq (w : V) (hw : w ∈ q.support) : w ∈ U := by
      dsimp only [q] at hw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with ht' | he' | hd'
      · exact ht _ _ ht'
      · have hm : w = p.getVert i.val ∨ w = p.getVert j.val := by simpa using he'
        rcases hm with rfl | rfl <;> exact hp _ (p.getVert_mem_support _)
      · exact hd _ _ hd'
    have hl := hmin q hq
    have hi' : i.val < j.val := hi
    have hli := i.isLt
    have hlj := j.isLt
    simp [q, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
      min_eq_left (show i.val ≤ p.length by omega)] at hl
    omega
  refine ⟨⟨p.length, fun i => p.getVert i.val, hInj, p.getVert_zero, p.getVert_length,
    fun i => hp _ (p.getVert_mem_support i.val), ?_⟩⟩
  intro i j
  constructor
  · intro ha
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Or.inl (hconsecutive i j hlt ha)
    · exact (G.ne_of_adj ha rfl).elim
    · exact Or.inr (hconsecutive j i hgt ha.symm)
  · intro hstep
    rcases hstep with hstep | hstep
    · have hle : i.val < p.length := by have := j.isLt; omega
      simpa [hstep] using p.adj_getVert_succ hle
    · have hle : j.val < p.length := by have := i.isLt; omega
      simpa [hstep] using (p.adj_getVert_succ hle).symm

omit [DecidableEq V] in
private theorem ChordlessPath.vertex_eq_first {U : Set V} {a b : V} (p : ChordlessPath G U a b)
    (i : Fin (p.length + 1)) : p.vertex i = a ↔ i.val = 0 := by
  constructor
  · intro h
    exact Fin.ext_iff.mp (p.injective (h.trans p.first.symm))
  · intro hi
    exact (congrArg p.vertex (Fin.ext hi)).trans p.first

omit [DecidableEq V] in
private theorem ChordlessPath.vertex_eq_last {U : Set V} {a b : V} (p : ChordlessPath G U a b)
    (i : Fin (p.length + 1)) : p.vertex i = b ↔ i.val = p.length := by
  constructor
  · intro h
    exact Fin.ext_iff.mp (p.injective (h.trans p.last.symm))
  · intro hi
    exact (congrArg p.vertex (Fin.ext hi)).trans p.last

omit [DecidableEq V] in
private theorem ChordlessPath.length_ge_two {U : Set V} {a b : V} (p : ChordlessPath G U a b)
    (hne : a ≠ b) (hadj : ¬ G.Adj a b) : 2 ≤ p.length := by
  by_contra! h
  have hp : p.length ≠ 0 := by
    intro hzero
    have he : (0 : Fin (p.length + 1)) = Fin.last p.length := Fin.ext (by simp [hzero])
    exact hne (p.first.symm.trans ((congrArg p.vertex he).trans p.last))
  have hone : p.length = 1 := by omega
  have hadj' := (p.adj_iff 0 (Fin.last p.length)).mpr (Or.inl (by simp [hone]))
  exact hadj (by simpa only [p.first, p.last] using hadj')

omit [DecidableEq V] in
private theorem ChordlessPath.interior_mem {C : Set V} {a b : V}
    (p : ChordlessPath G (insert a (insert b C)) a b) (i : Fin (p.length + 1))
    (h₀ : i.val ≠ 0) (hl : i.val ≠ p.length) : p.vertex i ∈ C :=
  (Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp (p.inside i)).resolve_left
    (fun h => h₀ ((p.vertex_eq_first G i).mp h)))).resolve_left
    (fun h => hl ((p.vertex_eq_last G i).mp h))

omit [DecidableEq V] in
private theorem chordless_paths_make_cycle {s : Finset V} {C D : Set V} {u v : V}
    (hC : C ⊆ (s : Set V)) (hD : D ⊆ (s : Set V)) (hu : u ∈ s) (hv : v ∈ s)
    (hCD : Disjoint C D) (hno : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (p : ChordlessPath G (insert u (insert v C)) u v)
    (q : ChordlessPath G (insert v (insert u D)) v u)
    (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) :
    Nonempty (SimpleGraph.cycleGraph (p.length + q.length) ↪g G.induce (s : Set V)) := by
  let k := p.length + q.length
  have hk : 4 ≤ k := by dsimp [k]; omega
  let l (i : Fin k) (h : i.val < p.length) : Fin (p.length + 1) := ⟨i.val, by omega⟩
  let r (i : Fin k) : Fin (q.length + 1) := ⟨i.val - p.length, by
    have hi := i.isLt
    dsimp [k] at hi
    omega⟩
  let f (i : Fin k) : V := if h : i.val < p.length then p.vertex (l i h) else q.vertex (r i)
  have hfl (i : Fin k) (hi : i.val < p.length) : f i = p.vertex (l i hi) := dif_pos hi
  have hfr (i : Fin k) (hi : ¬ i.val < p.length) : f i = q.vertex (r i) := dif_neg hi
  have hl_last (i : Fin k) (hi : i.val < p.length) : p.vertex (l i hi) ≠ v := by
    intro h
    have hval := (p.vertex_eq_last G _).mp h
    exact (ne_of_lt hi) hval
  have hr_last (i : Fin k) : q.vertex (r i) ≠ u := by
    intro h
    have hval := (q.vertex_eq_last G _).mp h
    change i.val - p.length = q.length at hval
    have hii := i.isLt
    dsimp [k] at hii
    omega
  have hmem (i : Fin k) : f i ∈ s := by
    unfold f
    split
    · rcases Set.mem_insert_iff.mp (p.inside (l i ‹_›)) with he | he
      · rwa [he]
      · rcases Set.mem_insert_iff.mp he with he | he
        · rwa [he]
        · exact hC he
    · rcases Set.mem_insert_iff.mp (q.inside (r i)) with he | he
      · rwa [he]
      · rcases Set.mem_insert_iff.mp he with he | he
        · rwa [he]
        · exact hD he
  have hDist (i j : Fin k) (hij : i.val < j.val) : f i ≠ f j := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [k] at hi hj
    by_cases hjl : j.val < p.length
    · rw [hfl i (by omega), hfl j hjl]
      intro he
      have he' := congrArg Fin.val (p.injective he)
      change i.val = j.val at he'
      omega
    · by_cases hil : i.val < p.length
      · rw [hfl i hil, hfr j hjl]
        by_cases hi0 : i.val = 0
        · rw [(p.vertex_eq_first G _).mpr hi0]
          exact Ne.symm (hr_last j)
        · by_cases hj0 : j.val = p.length
          · rw [(q.vertex_eq_first G _).mpr (by change j.val - p.length = 0; omega)]
            exact hl_last i hil
          · have hiC := p.interior_mem G (l i hil) hi0 (ne_of_lt hil)
            have hjD := q.interior_mem G (r j) (by change j.val - p.length ≠ 0; omega)
              (by change j.val - p.length ≠ q.length; omega)
            exact fun he => Set.disjoint_left.mp hCD hiC (he.symm ▸ hjD)
      · rw [hfr i hil, hfr j hjl]
        intro he
        have he' := congrArg Fin.val (q.injective he)
        change i.val - p.length = j.val - p.length at he'
        omega
  have hOrdered (i j : Fin k) (hij : i.val ≤ j.val) :
      G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val + 1 = k) := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [k] at hi hj ⊢
    by_cases hjl : j.val < p.length
    · rw [hfl i (by omega), hfl j hjl, p.adj_iff]
      dsimp [l]
      omega
    · by_cases hil : i.val < p.length
      · rw [hfl i hil, hfr j hjl]
        by_cases hi0 : i.val = 0
        · have hadj := q.adj_iff (Fin.last q.length) (r j)
          rw [q.last] at hadj
          rw [(p.vertex_eq_first G _).mpr hi0, hadj]
          dsimp [r]
          omega
        · by_cases hj0 : j.val = p.length
          · have hadj := p.adj_iff (l i hil) (Fin.last p.length)
            rw [p.last] at hadj
            rw [(q.vertex_eq_first G _).mpr (by change j.val - p.length = 0; omega), hadj]
            dsimp [l]
            omega
          · have hiC := p.interior_mem G (l i hil) hi0 (ne_of_lt hil)
            have hjD := q.interior_mem G (r j) (by change j.val - p.length ≠ 0; omega)
              (by change j.val - p.length ≠ q.length; omega)
            exact iff_of_false (hno _ hiC _ hjD) (by omega)
      · rw [hfr i hil, hfr j hjl, q.adj_iff]
        dsimp [r]
        omega
  refine ⟨{ toFun := fun i => ⟨f i, hmem i⟩, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j he
    have he' : f i = f j := congrArg (fun a : (s : Set V) => a.val) he
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun hij => hDist j i hij he'.symm) (le_of_not_gt fun hji => hDist i j hji he')
  · intro i j
    change G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph k).Adj i j
    rw [cycle_adj_iff_indices hk]
    by_cases hi : i.val ≤ j.val
    · rw [hOrdered i j hi]
      have hj := j.isLt
      have hii := i.isLt
      omega
    · rw [G.adj_comm, hOrdered j i (by omega)]
      have hj := j.isLt
      have hii := i.isLt
      omega

private def IsSeparator (s T : Finset V) (u v : V) : Prop :=
  T ⊆ s ∧ u ∉ T ∧ v ∉ T ∧ ¬ ReachableInside G ((s : Set V) \ (T : Set V)) u v

private theorem exists_minimal_separator (s : Finset V) {u v : V}
    (hne : u ≠ v) (hno : ¬ G.Adj u v) :
    ∃ T : Finset V, IsSeparator G s T u v ∧ ∀ W : Finset V, W ⊂ T → ¬ IsSeparator G s W u v := by
  classical
  let T := s.filter fun w => w ≠ u ∧ w ≠ v
  have hT : IsSeparator G s T u v := by
    refine ⟨Finset.filter_subset _ _, by simp [T], by simp [T], ?_⟩
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact hne rfl
    | @cons x y z e p =>
        have hy := hp y (p.support_subset_support_cons e p.start_mem_support)
        have he : y ≠ u := (G.ne_of_adj e).symm
        have hev : y = v := by
          by_contra h
          exact hy.2 (Finset.mem_filter.mpr ⟨hy.1, he, h⟩)
        exact hno (hev ▸ e)
  let P (n : ℕ) := ∃ W : Finset V, IsSeparator G s W u v ∧ W.card = n
  have hex : ∃ n, P n := ⟨T.card, T, hT, rfl⟩
  obtain ⟨W, hW, hcard⟩ := Nat.find_spec hex
  refine ⟨W, hW, fun Z hZW hZ => ?_⟩
  have hl : W.card ≤ Z.card := hcard ▸ Nat.find_min' hex ⟨Z, hZ, rfl⟩
  exact (not_lt_of_ge hl) (Finset.card_lt_card hZW)

private theorem separator_has_both_neighbors {s T : Finset V} {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (hT : IsSeparator G s T u v) (hmin : ∀ W : Finset V, W ⊂ T → ¬ IsSeparator G s W u v)
    {a : V} (ha : a ∈ T) :
    (∃ i, ReachableInside G ((s : Set V) \ (T : Set V)) u i ∧ G.Adj i a) ∧
    (∃ j, ReachableInside G ((s : Set V) \ (T : Set V)) v j ∧ G.Adj j a) := by
  classical
  let R : Set V := (s : Set V) \ (T : Set V)
  have hreach : ReachableInside G ((s : Set V) \ ((T.erase a : Finset V) : Set V)) u v := by
    by_contra hn
    exact hmin (T.erase a) (Finset.erase_ssubset ha)
      ⟨(Finset.erase_subset _ _).trans hT.1, fun hm => hT.2.1 (Finset.mem_of_mem_erase hm),
        fun hm => hT.2.2.1 (Finset.mem_of_mem_erase hm), hn⟩
  obtain ⟨p, hp⟩ := hreach.mono G (show (s : Set V) \ ((T.erase a : Finset V) : Set V) ⊆ insert a R from by
    intro w hw
    by_cases hwa : w = a
    · exact Set.mem_insert_iff.mpr (Or.inl hwa)
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨hw.1, fun hT' => hw.2 (Finset.mem_erase.mpr ⟨hwa, hT'⟩)⟩))
  have hap : a ∈ p.support := by
    by_contra hn
    exact hT.2.2.2 ⟨p, fun w hw => (Set.mem_insert_iff.mp (hp w hw)).resolve_left fun h => hn (h ▸ hw)⟩
  have huR : u ∈ R := ⟨hu, hT.2.1⟩
  have hvR : v ∈ R := ⟨hv, hT.2.2.1⟩
  have haR : a ∉ R := fun hm => hm.2 ha
  have hap' : a ∈ p.reverse.support := by simpa using hap
  have hp' (w : V) (hw : w ∈ p.reverse.support) : w ∈ insert a R := hp w (by simpa using hw)
  exact ⟨neighbor_in_reachable_region G haR (ReachableInside.middle G p hp hap) huR,
    neighbor_in_reachable_region G haR (ReachableInside.middle G p.reverse hp' hap') hvR⟩

omit [DecidableEq V] in
private theorem reachable_regions_disjoint {R : Set V} {u v : V} (h : ¬ ReachableInside G R u v) :
    Disjoint {w | ReachableInside G R u w} {w | ReachableInside G R v w} :=
  Set.disjoint_left.mpr fun _ hu hv => h (hu.trans G (hv.symm G))

omit [DecidableEq V] in
private theorem no_edge_between_reachable_regions {R : Set V} {u v : V} (h : ¬ ReachableInside G R u v)
    {x y : V} (hx : ReachableInside G R u x) (hy : ReachableInside G R v y) : ¬ G.Adj x y := by
  intro e
  exact h (hx.trans G ((ReachableInside.of_adj G (hx.right_mem G) (hy.right_mem G) e).trans G (hy.symm G)))

omit [DecidableEq V] in
private theorem reachable_inside_region {R : Set V} {u x y : V}
    (hx : ReachableInside G R u x) (hy : ReachableInside G R u y) :
    ReachableInside G {w | ReachableInside G R u w} x y := by
  obtain ⟨p, hp⟩ := (hx.symm G).trans G hy
  exact ⟨p, fun _ hw => hx.trans G (ReachableInside.middle G p hp hw)⟩

/-- A minimal separator of two vertices in an induced chordal graph is a clique. -/
private theorem minimal_separator_is_clique {s T : Finset V} {u v : V} (hs : ChordalOn G s)
    (hu : u ∈ s) (hv : v ∈ s) (hT : IsSeparator G s T u v)
    (hmin : ∀ W : Finset V, W ⊂ T → ¬ IsSeparator G s W u v) : G.IsClique (T : Set V) := by
  classical
  intro a ha b hb hab
  by_contra hn
  let R : Set V := (s : Set V) \ (T : Set V)
  let C : Set V := {w | ReachableInside G R u w}
  let D : Set V := {w | ReachableInside G R v w}
  obtain ⟨⟨aC, haC, eCa⟩, ⟨aD, haD, eDa⟩⟩ := separator_has_both_neighbors G hu hv hT hmin ha
  obtain ⟨⟨bC, hbC, eCb⟩, ⟨bD, hbD, eDb⟩⟩ := separator_has_both_neighbors G hu hv hT hmin hb
  have wa : a ∈ insert a (insert b C) := Set.mem_insert _ _
  have wb : b ∈ insert a (insert b C) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have wa' : a ∈ insert b (insert a D) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have wb' : b ∈ insert b (insert a D) := Set.mem_insert _ _
  have incC : C ⊆ insert a (insert b C) := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have incD : D ⊆ insert b (insert a D) := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hpathC : ReachableInside G (insert a (insert b C)) a b :=
    (ReachableInside.of_adj G wa (incC haC) eCa.symm).trans G
      (((reachable_inside_region G haC hbC).mono G incC).trans G
        (ReachableInside.of_adj G (incC hbC) wb eCb))
  have hpathD : ReachableInside G (insert b (insert a D)) b a :=
    (ReachableInside.of_adj G wb' (incD hbD) eDb.symm).trans G
      (((reachable_inside_region G hbD haD).mono G incD).trans G
        (ReachableInside.of_adj G (incD haD) wa' eDa))
  obtain ⟨p⟩ := exists_chordless_path G hpathC
  obtain ⟨q⟩ := exists_chordless_path G hpathD
  have hc : C ⊆ (s : Set V) := fun _ hh => (ReachableInside.right_mem G hh).1
  have hd : D ⊆ (s : Set V) := fun _ hh => (ReachableInside.right_mem G hh).1
  have hforbid (i : V) (hi : i ∈ C) (j : V) (hj : j ∈ D) : ¬ G.Adj i j :=
    no_edge_between_reachable_regions G hT.2.2.2 hi hj
  obtain ⟨e⟩ := chordless_paths_make_cycle G hc hd (hT.1 ha) (hT.1 hb)
    (reachable_regions_disjoint G hT.2.2.2) hforbid p q (p.length_ge_two G hab hn)
    (q.length_ge_two G hab.symm fun e => hn e.symm)
  exact (hs _ (by have := p.length_ge_two G hab hn; have := q.length_ge_two G hab.symm (fun e => hn e.symm); omega)).false e

private theorem clique_or_two_simplicial (s : Finset V) (h : ChordalOn G s) :
    G.IsClique (s : Set V) ∨
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v ∧ SimplicialIn G s u ∧ SimplicialIn G s v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
      by_cases hs : G.IsClique (s : Set V)
      · exact Or.inl hs
      · right
        obtain ⟨u, v, hne, hno⟩ := ((SimpleGraph.not_isClique_iff G (s := (s : Set V))).mp hs)
        have hu : u.val ∈ s := u.prop
        have hv : v.val ∈ s := v.prop
        obtain ⟨T, hT, hm⟩ := exists_minimal_separator G s (fun he => hne (Subtype.ext he)) hno
        have hTc := minimal_separator_is_clique G h hu hv hT hm
        let R : Set V := (s : Set V) \ (T : Set V)
        have choose_side (a b : V) (ha : a ∈ s) (hb : b ∈ s) (haT : a ∉ T) (hbT : b ∉ T)
            (hab : ¬ ReachableInside G R a b) : ∃ w, ReachableInside G R a w ∧ SimplicialIn G s w := by
          let S := T ∪ s.filter (fun w => ReachableInside G R a w)
          have hS : S ⊆ s := Finset.union_subset hT.1 (Finset.filter_subset _ _)
          have hbS : b ∉ S := by
            intro hm'
            exact ((Finset.mem_union.mp hm').elim hbT fun h' => hab (Finset.mem_filter.mp h').2)
          have hSne : S ≠ s := fun he => hbS (by simpa only [he] using hb)
          have hSlt : S ⊂ s := lt_of_le_of_ne hS hSne
          have haS : a ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨ha, ReachableInside.refl G ⟨ha, haT⟩⟩)
          have hLift (w : V) (hw : ReachableInside G R a w) (hwS : SimplicialIn G S w) :
              SimplicialIn G s w := by
            have hneighbor (x : V) (hx : x ∈ s ∧ G.Adj w x) : x ∈ S ∧ G.Adj w x := by
              refine ⟨?_, hx.2⟩
              by_cases hxT : x ∈ T
              · exact Finset.mem_union_left _ hxT
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨hx.1, hw.trans G (ReachableInside.of_adj G (hw.right_mem G) ⟨hx.1, hxT⟩ hx.2)⟩)
            intro x hx y hy hxy
            exact hwS (hneighbor x hx) (hneighbor y hy) hxy
          rcases ih S hSlt (chordalOn_mono G h hS) with hfull | ⟨x, hx, y, hy, hxy, hnxy, hxS, hyS⟩
          · have haR : ReachableInside G R a a := ReachableInside.refl G ⟨ha, haT⟩
            exact ⟨a, haR, hLift a haR (hfull.subset fun _ h' => h'.1)⟩
          · by_cases hxT : x ∈ T
            · have hyT : y ∉ T := fun ht => hnxy (hTc hxT ht hxy)
              have hyR := (Finset.mem_filter.mp ((Finset.mem_union.mp hy).resolve_left hyT)).2
              exact ⟨y, hyR, hLift y hyR hyS⟩
            · have hxR := (Finset.mem_filter.mp ((Finset.mem_union.mp hx).resolve_left hxT)).2
              exact ⟨x, hxR, hLift x hxR hxS⟩
        obtain ⟨x, hxR, hx⟩ := choose_side u.val v.val hu hv hT.2.1 hT.2.2.1 hT.2.2.2
        obtain ⟨y, hyR, hy⟩ := choose_side v.val u.val hv hu hT.2.2.1 hT.2.1 fun he => hT.2.2.2 (he.symm G)
        have hxmem : x ∈ s := (hxR.right_mem G).1
        have hymem : y ∈ s := (hyR.right_mem G).1
        have hxy : x ≠ y := fun he => hT.2.2.2 (hxR.trans G ((he.symm ▸ hyR).symm G))
        exact ⟨x, hxmem, y, hymem, hxy, no_edge_between_reachable_regions G hT.2.2.2 hxR hyR, hx, hy⟩

/-- “完全消去次序”. A finite induced graph is chordal precisely when it admits
successive deletion of simplicial vertices. -/
theorem chordalOn_iff_perfect_elimination (s : Finset V) : ChordalOn G s ↔ HasPerfectElimination G s := by
  constructor
  · intro h
    induction s using Finset.strongInductionOn with
    | _ s ih =>
        by_cases hs : s.Nonempty
        · have hvertex : ∃ v ∈ s, SimplicialIn G s v := by
            rcases clique_or_two_simplicial G s h with hc | ⟨u, hu, v, hv, hne, hn, hus, hvs⟩
            · obtain ⟨v, hv⟩ := hs
              exact ⟨v, hv, hc.subset fun _ hh => hh.1⟩
            · exact ⟨u, hu, hus⟩
          obtain ⟨v, hv, hsimp⟩ := hvertex
          have hsub : s.erase v ⊆ s := Finset.erase_subset _ _
          have hrest := ih (s.erase v) (Finset.erase_ssubset hv) (chordalOn_mono G h hsub)
          have hsimp' : SimplicialIn G (s.erase v) v := by
            intro i hi j hj hij
            exact hsimp ⟨hsub hi.1, hi.2⟩ ⟨hsub hj.1, hj.2⟩ hij
          simpa only [Finset.insert_erase hv] using HasPerfectElimination.insert hrest (Finset.notMem_erase v s) hsimp'
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          exact .empty
  · exact chordalOn_of_perfect_elimination G

end Graph

section Border

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A symmetric scalar border around a matrix sharing the given off-diagonal column. -/
def bordered_matrix (d : ℝ) (b : ι → ℝ) (B : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (Matrix.replicateCol Unit fun _ : Unit => d) (Matrix.replicateRow Unit b)
    (Matrix.replicateCol Unit b) B

/-- The scalar Schur remainder uses the existing Moore–Penrose inverse. -/
noncomputable def singular_schur_remainder (d : ℝ) (b : ι → ℝ) (B : Matrix ι ι ℝ) : ℝ :=
  d - b ⬝ᵥ (moorePenroseMatrix B *ᵥ b)

private theorem range_mem_of_psd_border {d : ℝ} {b : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (hM : (bordered_matrix d b B).PosSemidef) :
    b ∈ LinearMap.range B.mulVecLin := by
  have hker (x : ι → ℝ) (hx : B *ᵥ x = 0) : b ⬝ᵥ x = 0 := by
    let y : Unit ⊕ ι → ℝ := Sum.elim 0 x
    have hBy : bordered_matrix d b B *ᵥ y = Sum.elim (fun _ => b ⬝ᵥ x) 0 := by
      rw [bordered_matrix, fromBlocks_mulVec]
      simp [y, hx, Matrix.replicateRow_mulVec_eq_const, Function.const_def]
    have he : star y ⬝ᵥ bordered_matrix d b B *ᵥ y = 0 := by
      rw [hBy, dotProduct, Fintype.sum_sum_type]
      simp [y]
    have hy := (hM.dotProduct_mulVec_zero_iff y).mp he
    simpa only [hBy, Sum.elim_inl, Pi.zero_apply] using congrFun hy (Sum.inl ())
  have hb : toLp 2 b ∈ B.toEuclideanLin.kerᗮ := by
    intro x hx
    have hx' : B *ᵥ x.ofLp = 0 := by
      have he := LinearMap.mem_ker.mp hx
      simp only [Matrix.toLpLin_apply] at he
      simpa using congrArg WithLp.ofLp he
    change b ⬝ᵥ star x.ofLp = 0
    simpa only [star_trivial] using hker x.ofLp hx'
  have hs : B.toEuclideanLin.adjoint = B.toEuclideanLin :=
    (Matrix.isHermitian_iff_isSymmetric.mp hB).adjoint_eq
  rw [LinearMap.orthogonal_ker, hs] at hb
  obtain ⟨x, hx⟩ := hb
  exact ⟨x.ofLp, by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx⟩

private theorem mulVec_moorePenrose_of_mem_range (B : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : b ∈ LinearMap.range B.mulVecLin) :
    B *ᵥ (moorePenroseMatrix B *ᵥ b) = b := by
  have hb' : toLp 2 b ∈ B.toEuclideanLin.range := by
    obtain ⟨x, hx⟩ := hb
    exact ⟨toLp 2 x, by rw [Matrix.toLpLin_toLp]; exact congrArg (toLp 2) hx⟩
  have he := (map_moorePenrose B.toEuclideanLin (toLp 2 b)).trans
    (B.toEuclideanLin.range.starProjection_eq_self_iff.mpr hb')
  rw [moorePenroseMatrix_mulVec]
  simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp he

omit [DecidableEq ι] [DecidableEq κ] in
private theorem block_diagonal_rank (A : Matrix κ κ ℝ) (B : Matrix ι ι ℝ) :
    (fromBlocks A (0 : Matrix κ ι ℝ) (0 : Matrix ι κ ℝ) B).rank = A.rank + B.rank := by
  let T : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := fromBlocks A 0 0 B
  let e := LinearEquiv.sumArrowLequivProdArrow κ ι ℝ ℝ
  let f := A.mulVecLin.prodMap B.mulVecLin
  have hcomp : e.toLinearMap.comp T.mulVecLin = f.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext i
      simp [T, e, f, Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow_apply_fst]
      rfl
    · funext i
      simp [T, e, f, Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow_apply_snd]
      rfl
  have heq : Module.finrank ℝ T.mulVecLin.range = Module.finrank ℝ f.range := by
    rw [← LinearEquiv.finrank_map_eq e, ← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]
  change T.rank = A.rank + B.rank
  rw [Matrix.rank, heq]
  change Module.finrank ℝ (A.mulVecLin.prodMap B.mulVecLin).range = _
  rw [LinearMap.range_prodMap]
  let p := A.mulVecLin.range
  let q := B.mulVecLin.range
  let e' : p.prod q ≃ₗ[ℝ] p × q :=
    { toFun := fun x => (⟨x.val.1, x.prop.1⟩, ⟨x.val.2, x.prop.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.prop, x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e'.finrank_eq.trans Module.finrank_prod

private theorem border_factorization (d : ℝ) (b c : ι → ℝ) (B : Matrix ι ι ℝ)
    (hB : B.IsHermitian) (hc : B *ᵥ c = b) :
    let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 (replicateCol Unit c) 1
    bordered_matrix d b B = star U * bordered_matrix (d - b ⬝ᵥ c) 0 B * U := by
  intro U
  have hcol : B * replicateCol Unit c = replicateCol Unit b := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hc i
  have hrow : replicateRow Unit c * B = replicateRow Unit b := by
    have ht := congrArg Matrix.transpose hcol
    have hs : Bᵀ = B := by simpa [Matrix.conjTranspose] using hB.eq
    simpa [Matrix.transpose_mul, hs] using ht
  have hscalar : replicateRow Unit b * replicateCol Unit c = replicateCol Unit (fun _ : Unit => b ⬝ᵥ c) := by
    ext i j
    simp [Matrix.mul_apply, dotProduct]
  simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose, bordered_matrix, Matrix.fromBlocks_multiply, hrow, hcol, hscalar]
  ext i j
  simp

private theorem singleton_block_eq_diagonal (d : ℝ) :
    replicateCol Unit (fun _ : Unit => d) = diagonal (fun _ : Unit => d) := by
  ext i j
  cases i
  cases j
  simp

omit [DecidableEq ι] in
private theorem zero_border_posSemidef_iff {d : ℝ} {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (bordered_matrix d 0 B).PosSemidef ↔ 0 ≤ d := by
  constructor
  · intro h
    simpa [bordered_matrix] using h.diag_nonneg (i := Sum.inl ())
  · intro hd
    let A := diagonal (fun _ : Unit => d)
    have hA : A.PosSemidef := .diagonal fun _ => hd
    have heq : bordered_matrix d 0 B = fromBlocks A 0 0 B := by
      simp [bordered_matrix, A, singleton_block_eq_diagonal]
    rw [heq]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change (fromBlocks A 0 0 B)ᴴ = _
      simp only [fromBlocks_conjTranspose, hA.1.eq, hB.1.eq, conjTranspose_zero]
    · intro x
      have hx : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
        funext i
        cases i <;> rfl
      rw [fromBlocks_mulVec, hx, zero_mulVec, zero_mulVec, add_zero, zero_add,
        sumElim_dotProduct_sumElim]
      exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

omit [DecidableEq ι] in
private theorem zero_border_posDef_iff {d : ℝ} {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (bordered_matrix d 0 B).PosDef ↔ 0 < d := by
  constructor
  · intro h
    simpa [bordered_matrix] using h.diag_pos (i := Sum.inl ())
  · intro hd
    let A := diagonal (fun _ : Unit => d)
    have hA : A.PosDef := .diagonal fun _ => hd
    have heq : bordered_matrix d 0 B = fromBlocks A 0 0 B := by
      simp [bordered_matrix, A, singleton_block_eq_diagonal]
    rw [heq]
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · change (fromBlocks A 0 0 B)ᴴ = _
      simp only [fromBlocks_conjTranspose, hA.1.eq, hB.1.eq, conjTranspose_zero]
    · intro x hx
      have hstar : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
        funext i
        cases i <;> rfl
      rw [fromBlocks_mulVec, hstar, zero_mulVec, zero_mulVec, add_zero, zero_add,
        sumElim_dotProduct_sumElim]
      by_cases hl : x ∘ Sum.inl = 0
      · have hr : x ∘ Sum.inr ≠ 0 := by
          intro h
          apply hx
          rw [← Sum.elim_comp_inl_inr x, hl, h]
          funext i
          cases i <;> rfl
        exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_pos hr)
      · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl) (hB.posSemidef.dotProduct_mulVec_nonneg _)

private theorem bordered_posSemidef_iff_of_solution {d : ℝ} {b c : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hc : B *ᵥ c = b) : (bordered_matrix d b B).PosSemidef ↔ 0 ≤ d - b ⬝ᵥ c := by
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 (replicateCol Unit c) 1
  have hU : IsUnit U := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [border_factorization d b c B hB.isHermitian hc]
  exact (hU.posSemidef_star_left_conjugate_iff).trans (zero_border_posSemidef_iff hB)

/-- Positive definite scalar extension given a solution to the shared-block equation. -/
theorem bordered_posDef_iff_of_solution {d : ℝ} {b c : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hc : B *ᵥ c = b) : (bordered_matrix d b B).PosDef ↔ 0 < d - b ⬝ᵥ c := by
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 (replicateCol Unit c) 1
  have hU : IsUnit U := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [border_factorization d b c B hB.isHermitian hc]
  exact (hU.posDef_star_left_conjugate_iff).trans (zero_border_posDef_iff hB)

/-- “奇异块也能拼接”. A singular shared block is allowed if the border lies in its
range and the Moore–Penrose Schur remainder is nonnegative. -/
theorem bordered_posSemidef_iff {d : ℝ} {b : ι → ℝ} {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    (bordered_matrix d b B).PosSemidef ↔
      b ∈ LinearMap.range B.mulVecLin ∧ 0 ≤ singular_schur_remainder d b B := by
  constructor
  · intro h
    have hb := range_mem_of_psd_border hB.isHermitian h
    exact ⟨hb, (bordered_posSemidef_iff_of_solution hB (mulVec_moorePenrose_of_mem_range B hb)).mp h⟩
  · rintro ⟨hb, hd⟩
    exact (bordered_posSemidef_iff_of_solution hB (mulVec_moorePenrose_of_mem_range B hb)).mpr hd

private theorem rank_bordered_of_solution {d : ℝ} {b c : ι → ℝ} {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (hc : B *ᵥ c = b) (hd : 0 ≤ d - b ⬝ᵥ c) :
    (bordered_matrix d b B).rank = B.rank + if 0 < d - b ⬝ᵥ c then 1 else 0 := by
  classical
  let s := d - b ⬝ᵥ c
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 (replicateCol Unit c) 1
  have hU : IsUnit U := isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [border_factorization d b c B hB hc,
    Matrix.rank_mul_eq_left_of_isUnit_det U _ (U.isUnit_iff_isUnit_det.mp hU),
    Matrix.rank_mul_eq_right_of_isUnit_det (star U) _ ((star U).isUnit_iff_isUnit_det.mp hU.star)]
  change (bordered_matrix s 0 B).rank = B.rank + if 0 < s then 1 else 0
  rw [bordered_matrix, replicateRow_zero, replicateCol_zero, block_diagonal_rank,
    singleton_block_eq_diagonal, Matrix.rank_diagonal, add_comm]
  congr 1
  by_cases hs : 0 < s
  · simp [hs, hs.ne']
  · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) hd
    simp [hs0]

/-- The scalar border contributes one to the rank exactly when its Schur
remainder is strictly positive. -/
theorem rank_bordered_of_posSemidef {d : ℝ} {b : ι → ℝ} {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (h : (bordered_matrix d b B).PosSemidef) :
    (bordered_matrix d b B).rank = B.rank + if 0 < singular_schur_remainder d b B then 1 else 0 := by
  obtain ⟨hb, hd⟩ := (bordered_posSemidef_iff hB).mp h
  exact rank_bordered_of_solution hB.isHermitian (mulVec_moorePenrose_of_mem_range B hb) hd

end Border


section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
/-- The Gram rank is the dimension of the span of the vectors, including a
possibly empty or linearly dependent family. -/
theorem rank_gram_eq_finrank_span (x : ι → E) :
    (Matrix.gram ℝ x).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  let e := stdOrthonormalBasis ℝ E
  let T : Matrix (Fin (Module.finrank ℝ E)) ι ℝ := of fun i j => e.repr (x j) i
  let L : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    e.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)
  have hgram : Matrix.gram ℝ x = Tᴴ * T := Matrix.gram_eq_conjTranspose_mul e x
  have hspan : (Submodule.span ℝ (Set.range x)).map L.toLinearMap = Submodule.span ℝ (Set.range T.col) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hgram, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols, ← hspan,
    LinearEquiv.finrank_map_eq]

/-- A positive semidefinite real matrix has a Gram representation in Euclidean space. -/
theorem exists_euclidean_gram_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ x : ι → EuclideanSpace ℝ ι, Matrix.gram ℝ x = A := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨fun i => toLp 2 (B.col i), ?_⟩
  ext i j
  change (B.col j) ⬝ᵥ star (B.col i) = (star B * B) i j
  simp [dotProduct, mul_comm, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.col]

private theorem exists_orthogonal_energy (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) {d : ℝ} (hd : 0 < d) :
    ∃ z : E, z ∈ Wᗮ ∧ ⟪z, z⟫_ℝ = d := by
  have hne : Wᗮ ≠ ⊥ := by
    intro he
    have hf := W.finrank_add_finrank_orthogonal
    rw [he, finrank_bot, add_zero] at hf
    exact (ne_of_lt hW) hf
  obtain ⟨u, hu, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(Real.sqrt d / ‖u‖) • u, Wᗮ.smul_mem _ hu, ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hune), Real.sq_sqrt hd.le]

omit [FiniteDimensional ℝ E] in
private theorem exists_border_projection (x : ι → E) {b : ι → ℝ}
    (hb : b ∈ LinearMap.range (Matrix.gram ℝ x).mulVecLin) :
    ∃ w ∈ Submodule.span ℝ (Set.range x),
      (∀ i, ⟪x i, w⟫_ℝ = b i) ∧
      ⟪w, w⟫_ℝ = b ⬝ᵥ (moorePenroseMatrix (Matrix.gram ℝ x) *ᵥ b) := by
  let c := moorePenroseMatrix (Matrix.gram ℝ x) *ᵥ b
  let w := ∑ i, c i • x i
  have hc : Matrix.gram ℝ x *ᵥ c = b := mulVec_moorePenrose_of_mem_range _ hb
  have hw (i : ι) : ⟪x i, w⟫_ℝ = b i := by
    simpa [w, inner_sum, real_inner_smul_right, Matrix.mulVec, Matrix.gram_apply, dotProduct, mul_comm] using congrFun hc i
  have hm : w ∈ Submodule.span ℝ (Set.range x) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨w, hm, hw, ?_⟩
  change ⟪∑ i, c i • x i, w⟫_ℝ = b ⬝ᵥ c
  simp [sum_inner, real_inner_smul_left, hw, dotProduct, mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem inner_self_add_orthogonal {W : Submodule ℝ E} {w z : E}
    (hw : w ∈ W) (hz : z ∈ Wᗮ) : ⟪w + z, w + z⟫_ℝ = ⟪w, w⟫_ℝ + ⟪z, z⟫_ℝ := by
  have hp := (Submodule.mem_orthogonal _ _).mp hz w hw
  have hp' : ⟪z, w⟫_ℝ = 0 := (real_inner_comm w z).trans hp
  simp only [inner_add_left, inner_add_right, hp, hp', add_zero, zero_add]

/-- Extend a Gram family by a prescribed scalar border, within any ambient
dimension that is at least the bordered matrix rank. -/
theorem exists_gram_scalar_extension (x : ι → E) (d : ℝ) (b : ι → ℝ)
    (h : (bordered_matrix d b (Matrix.gram ℝ x)).PosSemidef)
    (hrank : (bordered_matrix d b (Matrix.gram ℝ x)).rank ≤ Module.finrank ℝ E) :
    ∃ y : E, ⟪y, y⟫_ℝ = d ∧ ∀ i, ⟪x i, y⟫_ℝ = b i := by
  let W := Submodule.span ℝ (Set.range x)
  let s := singular_schur_remainder d b (Matrix.gram ℝ x)
  have hB := Matrix.posSemidef_gram ℝ x
  obtain ⟨hb, hs⟩ := (bordered_posSemidef_iff hB).mp h
  obtain ⟨w, hw, hfit, hwenergy⟩ := exists_border_projection x hb
  have htotal : ⟪w, w⟫_ℝ + s = d := by
    dsimp [s, singular_schur_remainder]
    linarith
  by_cases hzero : s = 0
  · exact ⟨w, by simpa [hzero] using htotal, hfit⟩
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hzero)
    have hfin : Module.finrank ℝ W < Module.finrank ℝ E := by
      rw [rank_bordered_of_posSemidef hB h, rank_gram_eq_finrank_span, if_pos hspos] at hrank
      exact hrank
    obtain ⟨z, hz, hze⟩ := exists_orthogonal_energy W hfin hspos
    refine ⟨w + z, (inner_self_add_orthogonal hw hz).trans (by rwa [hze]), ?_⟩
    intro i
    have horth := (Submodule.mem_orthogonal _ _).mp hz (x i) (Submodule.subset_span (Set.mem_range_self i))
    rw [inner_add_right, hfit, horth, add_zero]

end Gram

section Completion

variable {V : Type*} [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def insert_sum_equiv (s : Finset V) (v : V) (h : v ∉ s) : Unit ⊕ ↥s ≃ (insert v s : Finset V) :=
  ((Equiv.sumCongr (Equiv.equivPUnit Unit : Unit ≃ PUnit.{1}) (Equiv.refl (↥s))).trans
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit.{0} _).symm)).trans
      (Finset.subtypeInsertEquivOption h).symm

private theorem insert_sum_equiv_inl (s : Finset V) (v : V) (h : v ∉ s) (u : Unit) :
    ((insert_sum_equiv s v h) (.inl u)).val = v := by
  cases u
  rfl

private theorem insert_sum_equiv_inr (s : Finset V) (v : V) (h : v ∉ s) (i : s) :
    ((insert_sum_equiv s v h) (.inr i)).val = i.val := rfl

/-- On a perfect elimination order, clique positivity and an ambient bound on
all clique ranks give a Gram representation of the specified partial matrix. -/
theorem exists_gram_completion_of_perfect_elimination (G : SimpleGraph V) (A : Matrix V V ℝ)
    (hA : A.IsSymm) {s : Finset V} (h : HasPerfectElimination G s)
    (hLocal : ∀ t : Finset V, t ⊆ s → G.IsClique (t : Set V) →
      (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosSemidef ∧
        (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).rank ≤ Module.finrank ℝ E) :
    ∃ x : V → E, ∀ i ∈ s, ∀ j ∈ s, (i = j ∨ G.Adj i j) → ⟪x i, x j⟫_ℝ = A i j := by
  classical
  induction h with
  | empty => exact ⟨0, by simp⟩
  | @insert s v h hv hcl ih =>
      obtain ⟨x, hx⟩ := ih fun t ht hct => hLocal t (ht.trans (Finset.subset_insert _ _)) hct
      let N := s.filter (fun u => G.Adj v u)
      have hN : N ⊆ s := Finset.filter_subset _ _
      have hvN : v ∉ N := fun hm => hv (hN hm)
      have hNc : G.IsClique (N : Set V) := by
        intro i hi j hj hij
        exact hcl (Finset.mem_filter.mp hi) (Finset.mem_filter.mp hj) hij
      have hNvc : G.IsClique ((insert v N : Finset V) : Set V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hvN]
        exact ⟨hNc, fun u hu => (Finset.mem_filter.mp hu).2⟩
      have hNvs : insert v N ⊆ insert v s := Finset.insert_subset_insert _ hN
      obtain ⟨hpos, hrank⟩ := hLocal (insert v N) hNvs hNvc
      let b : N → ℝ := fun i => A i.val v
      let xN : N → E := fun i => x i.val
      let e := insert_sum_equiv N v hvN
      have hsub : (A.submatrix (fun i : ↥(insert v N) => i.val) (fun j : ↥(insert v N) => j.val)).submatrix e e =
          bordered_matrix (A v v) b (Matrix.gram ℝ xN) := by
        ext i j
        cases i with
        | inl i =>
            cases j with
            | inl j => simp [bordered_matrix, e, insert_sum_equiv_inl]
            | inr j => simpa [bordered_matrix, b, e, insert_sum_equiv_inl, insert_sum_equiv_inr] using hA.apply j.val v
        | inr i =>
            cases j with
            | inl j => simp [bordered_matrix, b, e, insert_sum_equiv_inl, insert_sum_equiv_inr]
            | inr j =>
                have hs : i.val = j.val ∨ G.Adj i.val j.val :=
                  or_iff_not_imp_left.mpr fun hij => hNc i.prop j.prop hij
                simpa [bordered_matrix, e, insert_sum_equiv_inr, Matrix.gram_apply, xN] using
                  (hx i.val (hN i.prop) j.val (hN j.prop) hs).symm
      have hglue : (bordered_matrix (A v v) b (Matrix.gram ℝ xN)).PosSemidef :=
        hsub ▸ hpos.submatrix e
      have hdim : (bordered_matrix (A v v) b (Matrix.gram ℝ xN)).rank ≤ Module.finrank ℝ E := by
        rw [← hsub, Matrix.rank_submatrix _ e e]
        exact hrank
      obtain ⟨z, hzd, hzfit⟩ := exists_gram_scalar_extension xN (A v v) b hglue hdim
      let y := Function.update x v z
      refine ⟨y, ?_⟩
      intro i hi j hj hknown
      by_cases hiv : i = v
      · subst i
        by_cases hjv : j = v
        · subst j
          simpa [y] using hzd
        · have hjN : j ∈ N := Finset.mem_filter.mpr
            ⟨(Finset.mem_insert.mp hj).resolve_left hjv, hknown.resolve_left (Ne.symm hjv)⟩
          have he := (real_inner_comm (x j) z).trans ((hzfit ⟨j, hjN⟩).trans (hA.apply v j))
          simpa [y, hjv] using he
      · by_cases hjv : j = v
        · subst j
          have hiN : i ∈ N := Finset.mem_filter.mpr
            ⟨(Finset.mem_insert.mp hi).resolve_left hiv, (hknown.resolve_left hiv).symm⟩
          simpa [y, hiv, xN, b] using hzfit ⟨i, hiN⟩
        · simpa [y, hiv, hjv] using hx i ((Finset.mem_insert.mp hi).resolve_left hiv)
            j ((Finset.mem_insert.mp hj).resolve_left hjv) hknown

variable [Fintype V]

/-- The largest rank among all fully specified principal clique blocks. -/
noncomputable def maximum_clique_rank (G : SimpleGraph V) (A : Matrix V V ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Finset V => G.IsClique (t : Set V)).sup
    fun t => (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).rank

private theorem clique_rank_le_maximum (G : SimpleGraph V) (A : Matrix V V ℝ) (t : Finset V)
    (ht : G.IsClique (t : Set V)) :
    (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).rank ≤ maximum_clique_rank G A := by
  classical
  exact Finset.le_sup (f := fun t : Finset V => (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).rank)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

/-- Every clique block of a positive semidefinite completion is positive
semidefinite. The rank of any such completion bounds the largest clique rank. -/
theorem clique_conditions_of_posSemidef_completion (G : SimpleGraph V) {A X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hC : Completes G A X) :
    (∀ t : Finset V, G.IsClique (t : Set V) → (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosSemidef) ∧
      maximum_clique_rank G A ≤ X.rank := by
  classical
  obtain ⟨x, hx⟩ := exists_euclidean_gram_of_posSemidef hX
  have heq (t : Finset V) (ht : G.IsClique (t : Set V)) :
      A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val) = Matrix.gram ℝ (x ∘ Subtype.val) := by
    ext i j
    have hknown : i.val = j.val ∨ G.Adj i.val j.val :=
      or_iff_not_imp_left.mpr fun hij => ht i.prop j.prop hij
    have he := hC i.val j.val hknown
    rwa [← Matrix.submatrix_gram, hx, Matrix.submatrix_apply, eq_comm]
  refine ⟨fun t ht => heq t ht ▸ Matrix.posSemidef_gram _ _, ?_⟩
  unfold maximum_clique_rank
  apply Finset.sup_le
  intro t ht
  rw [heq t (Finset.mem_filter.mp ht).2, ← hx, rank_gram_eq_finrank_span, rank_gram_eq_finrank_span]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- On a perfect elimination order, the minimum positive semidefinite
completion rank is attained and is the maximum of the clique ranks. -/
theorem least_completion_rank_of_perfect_elimination (G : SimpleGraph V) (A : Matrix V V ℝ)
    (hA : A.IsSymm) (h : HasPerfectElimination G Finset.univ)
    (hLocal : ∀ t : Finset V, G.IsClique (t : Set V) → (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosSemidef) :
    IsLeast ((fun X : Matrix V V ℝ => X.rank) '' {X | X.PosSemidef ∧ Completes G A X})
      (maximum_clique_rank G A) := by
  classical
  let r := maximum_clique_rank G A
  let E := EuclideanSpace ℝ (Fin r)
  have hFin : Module.finrank ℝ E = r := finrank_euclideanSpace_fin
  obtain ⟨x, hx⟩ := exists_gram_completion_of_perfect_elimination (E := E) G A hA h
    (fun t ht hct => ⟨hLocal t hct, by rw [hFin]; exact clique_rank_le_maximum G A t hct⟩)
  let X := Matrix.gram ℝ x
  have hX : X.PosSemidef := Matrix.posSemidef_gram ℝ x
  have hC : Completes G A X := fun i j => hx i (Finset.mem_univ i) j (Finset.mem_univ j)
  have hXL := (clique_conditions_of_posSemidef_completion G hX hC).2
  have hXU : X.rank ≤ r := by
    rw [rank_gram_eq_finrank_span]
    exact (Submodule.finrank_le (Submodule.span ℝ (Set.range x))).trans_eq hFin
  refine ⟨⟨X, ⟨hX, hC⟩, le_antisymm hXU hXL⟩, ?_⟩
  rintro _ ⟨Y, ⟨hY, hCY⟩, rfl⟩
  exact (clique_conditions_of_posSemidef_completion G hY hCY).2

end Completion

section PositiveDefiniteCompletion

variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem positive_definite_has_diagonal_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : ∃ d > (0 : ℝ), d • (1 : Matrix ι ι ℝ) ≤ A := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨1, zero_lt_one, (Subsingleton.elim _ _).le⟩
  · have hspec (x : ℝ) (hx : x ∈ spectrum ℝ A) : 0 < x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hA.eigenvalues_pos i
    obtain ⟨d, hd, h⟩ := (CFC.exists_pos_algebraMap_le_iff (a := A) hA.isHermitian).mpr hspec
    exact ⟨d, hd, by simpa only [Algebra.algebraMap_eq_smul_one] using h⟩

/-- A perfect elimination order and positive definiteness of every clique
block yield a positive definite completion. -/
theorem exists_posDef_completion_of_perfect_elimination (G : SimpleGraph V) (A : Matrix V V ℝ)
    (hA : A.IsSymm) (h : HasPerfectElimination G Finset.univ)
    (hLocal : ∀ t : Finset V, G.IsClique (t : Set V) →
      (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosDef) : ∃ X, X.PosDef ∧ Completes G A X := by
  classical
  let T := {t : Finset V // G.IsClique (t : Set V)}
  let m (t : T) := Classical.choose (positive_definite_has_diagonal_margin (hLocal t.val t.prop))
  have hm (t : T) := Classical.choose_spec (positive_definite_has_diagonal_margin (hLocal t.val t.prop))
  let margins := Finset.univ.image m
  have hMargin : margins.Nonempty := ⟨m ⟨∅, by simp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let d := margins.min' hMargin
  have hd : 0 < d := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.min'_mem margins hMargin)
    exact (hm t).1.trans_eq ht
  have hdle (t : T) : d ≤ m t := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let A' := A - d • (1 : Matrix V V ℝ)
  have hSym : A'.IsSymm := hA.sub (Matrix.isSymm_one.smul _)
  have hPSD (t : Finset V) (ht : G.IsClique (t : Set V)) :
      (A'.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosSemidef := by
    let t' : T := ⟨t, ht⟩
    have hD : d • (1 : Matrix t t ℝ) ≤ m t' • 1 := sub_nonneg.mp (by
      rw [← sub_smul]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hdle t'))).nonneg)
    have hC : d • (1 : Matrix t t ℝ) ≤ A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val) :=
      hD.trans (hm t').2
    rw [← Matrix.nonneg_iff_posSemidef]
    change 0 ≤ A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val) -
      d • (1 : Matrix V V ℝ).submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)
    rw [Matrix.submatrix_one _ Subtype.val_injective]
    exact sub_nonneg.mpr hC
  obtain ⟨X, ⟨hX, hC⟩, hRank⟩ := (least_completion_rank_of_perfect_elimination G A' hSym h hPSD).1
  have hD : (d • (1 : Matrix V V ℝ)).PosDef := Matrix.PosDef.one.smul hd
  refine ⟨X + d • 1, Matrix.PosDef.posSemidef_add hX hD, ?_⟩
  intro i j hij
  rw [Matrix.add_apply, hC i j hij]
  simp [A']

end PositiveDefiniteCompletion

section Obstruction

private theorem cycle_neighbors_independent {k : ℕ} (hk : 4 ≤ k) {i j l : Fin k}
    (hj : (SimpleGraph.cycleGraph k).Adj i j) (hl : (SimpleGraph.cycleGraph k).Adj i l)
    (hne : j ≠ l) : ¬ (SimpleGraph.cycleGraph k).Adj j l := by
  have hiB := i.isLt
  have hjB := j.isLt
  have hlB := l.isLt
  have hne' : j.val ≠ l.val := fun h => hne (Fin.ext h)
  simp only [cycle_adj_iff_indices hk] at hj hl ⊢
  omega

private theorem positive_definite_of_unit_diagonal_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hs : A.IsSymm) (hd : ∀ i, A i i = 1) {t : ℝ} (ht : t < 1)
    (hrows : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ t) : A.PosDef := by
  have hH : A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  apply hH.posDef_iff_eigenvalues_pos.mpr
  intro i
  have he := hH.eigenvalues_mem_spectrum_real i
  have hE : Module.End.HasEigenvalue (Matrix.toLin' A) (hH.eigenvalues i) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact he
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball (A := A) hE
  have hb := (mem_closedBall_iff_norm').mp hj
  rw [hd, Real.norm_eq_abs] at hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hb.trans (hrows j))
  linarith

private theorem distance_sq_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1) :
    (dist u v) ^ 2 = 2 - 2 * ⟪u, v⟫_ℝ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hu, hv, real_inner_comm u v]
  ring

/-- The distance bound on a path followed by a sign-reversed closing edge. -/
theorem signed_cycle_distance_bound {k : ℕ} (hk : 4 ≤ k) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Fin k → E) (t : ℝ) (ht : t ≤ 1)
    (hunit : ∀ i, ⟪x i, x i⟫_ℝ = 1)
    (hstep : ∀ i j, i.val + 1 = j.val → ⟪x i, x j⟫_ℝ = t)
    (hclose : ⟪x ⟨0, by omega⟩, x ⟨k - 1, by omega⟩⟫_ℝ = -t) :
    2 + 2 * t ≤ ((k - 1 : ℕ) : ℝ) ^ 2 * (2 - 2 * t) := by
  let f (i : ℕ) := if hi : i < k then x ⟨i, hi⟩ else x ⟨0, by omega⟩
  have hd (i : ℕ) (hi : i < k - 1) : dist (f i) (f (i + 1)) = √(2 - 2 * t) := by
    have hi₁ : i < k := by omega
    have hi₂ : i + 1 < k := by omega
    have hs := distance_sq_of_unit (hunit ⟨i, hi₁⟩) (hunit ⟨i + 1, hi₂⟩)
    rw [hstep _ _ rfl] at hs
    simp only [f, dif_pos hi₁, dif_pos hi₂, ← hs, Real.sqrt_sq dist_nonneg]
  have hsum := dist_le_range_sum_of_dist_le (f := f) (k - 1) (d := fun _ => √(2 - 2 * t))
    (fun {i} hi => (hd i hi).le)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hdist : (dist (f 0) (f (k - 1))) ^ 2 = 2 + 2 * t := by
    have h0 : 0 < k := by omega
    have hlast : k - 1 < k := by omega
    simp only [f, dif_pos h0, dif_pos hlast]
    rw [distance_sq_of_unit (hunit _) (hunit _), hclose]
    ring
  have hs := (pow_le_pow_left₀ dist_nonneg hsum 2)
  rw [hdist, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 - 2 * t)] at hs
  exact hs

variable {V : Type*} [DecidableEq V] [Fintype V]

private def CycleAdjacent {k : ℕ} (f : Fin k ↪ V) (u v : V) : Prop :=
  ∃ i j, f i = u ∧ f j = v ∧ (SimpleGraph.cycleGraph k).Adj i j

private noncomputable def signed_cycle_data {k : ℕ} (hk : 4 ≤ k) (f : Fin k ↪ V) (t : ℝ) : Matrix V V ℝ := by
  classical
  exact of fun u v => if u = v then 1 else
    if CycleAdjacent f u v then
      if (u = f ⟨0, by omega⟩ ∧ v = f ⟨k - 1, by omega⟩) ∨
          (v = f ⟨0, by omega⟩ ∧ u = f ⟨k - 1, by omega⟩) then -t else t
    else 0

omit [DecidableEq V] [Fintype V] in
private theorem cycleAdjacent_comm {k : ℕ} (f : Fin k ↪ V) (u v : V) :
    CycleAdjacent f u v ↔ CycleAdjacent f v u := by
  constructor <;> rintro ⟨i, j, hi, hj, e⟩ <;> exact ⟨j, i, hj, hi, e.symm⟩

omit [Fintype V] in
private theorem signed_cycle_data_isSymm {k : ℕ} (hk : 4 ≤ k) (f : Fin k ↪ V) (t : ℝ) :
    (signed_cycle_data hk f t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · by_cases h : CycleAdjacent f i j
    · have h' := (cycleAdjacent_comm f i j).mp h
      simp [signed_cycle_data, hij, Ne.symm hij, h, h', or_comm]
    · have h' : ¬CycleAdjacent f j i := fun hp => h ((cycleAdjacent_comm f i j).mpr hp)
      simp [signed_cycle_data, hij, Ne.symm hij, h, h']

omit [Fintype V] in
private theorem signed_cycle_data_posDef_on_clique (G : SimpleGraph V) {k : ℕ} (hk : 4 ≤ k)
    (e : SimpleGraph.cycleGraph k ↪g G) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (s : Finset V)
    (hs : G.IsClique (s : Set V)) :
    ((signed_cycle_data hk e.toEmbedding t).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).PosDef := by
  classical
  let f := e.toEmbedding
  let A := signed_cycle_data hk f t
  refine positive_definite_of_unit_diagonal_row_bound ((signed_cycle_data_isSymm hk f t).submatrix _) (fun i => ?_) ht₁ (fun i => ?_)
  · simp [signed_cycle_data]
  · change ∑ j ∈ Finset.univ.erase i, ‖A i.val j.val‖ ≤ t
    by_cases hex : ∃ j ∈ Finset.univ.erase i, CycleAdjacent f i.val j.val
    · obtain ⟨j, hj, hej⟩ := hex
      have hzero (l : s) (hl : l ∈ Finset.univ.erase i) (hne : l ≠ j) : ‖A i.val l.val‖ = 0 := by
        have hn : ¬ CycleAdjacent f i.val l.val := by
          rintro ⟨a, b, ha, hb, he⟩
          obtain ⟨c, d, hc, hd, he'⟩ := hej
          obtain rfl : c = a := f.injective (hc.trans ha.symm)
          have hbd : b ≠ d := fun heq => hne (Subtype.ext (hb.symm.trans ((congrArg f heq).trans hd)))
          have hlj : l.val ≠ j.val := fun heq => hne (Subtype.ext heq)
          have hAdj : G.Adj (f b) (f d) := by rw [hb, hd]; exact hs l.prop j.prop hlj
          exact (cycle_neighbors_independent hk he he' hbd) (e.map_adj_iff.mp hAdj)
        have hne' : i.val ≠ l.val := fun he => (Finset.mem_erase.mp hl).1 (Subtype.ext he.symm)
        simp [A, signed_cycle_data, hn, hne']
      rw [Finset.sum_eq_single j hzero (fun hn => (hn hj).elim)]
      have hne : i.val ≠ j.val := fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he.symm)
      simp only [A, signed_cycle_data, of_apply, if_neg hne, if_pos hej]
      split <;> simp [Real.norm_eq_abs, abs_of_nonneg ht₀]
    · rw [Finset.sum_eq_zero]
      · exact ht₀
      · intro j hj
        have hne : i.val ≠ j.val := fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he.symm)
        have hnot : ¬ CycleAdjacent f i.val j.val := fun hc => hex ⟨j, hj, hc⟩
        simp [A, signed_cycle_data, hnot, hne]

/-- “无弦环的障碍”. Every nonchordal finite graph carries locally positive
definite specified data with no positive semidefinite completion. -/
theorem nonchordal_has_locally_posDef_without_completion (G : SimpleGraph V)
    (hc : ¬ ChordalOn G Finset.univ) :
    ∃ A : Matrix V V ℝ, A.IsSymm ∧
      (∀ s : Finset V, G.IsClique (s : Set V) →
        (A.submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).PosDef) ∧
      ¬∃ X, X.PosSemidef ∧ Completes G A X := by
  classical
  have hE : ∃ k : ℕ, 4 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ↪g G.induce ((Finset.univ : Finset V) : Set V)) := by
    by_contra hn
    apply hc
    intro k hk
    exact ⟨fun e => hn ⟨k, hk, ⟨e⟩⟩⟩
  obtain ⟨k, hk, ⟨e'⟩⟩ := hE
  let e := (SimpleGraph.Embedding.induce (G := G) _).comp e'
  let f := e.toEmbedding
  let n : ℝ := ((k - 1 : ℕ) : ℝ)
  let t := n ^ 2 / (n ^ 2 + 1)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let A := signed_cycle_data hk f t
  refine ⟨A, signed_cycle_data_isSymm hk f t, fun s hs =>
    signed_cycle_data_posDef_on_clique G hk e ht₀ ht₁ s hs, ?_⟩
  rintro ⟨X, hX, hC⟩
  obtain ⟨g, hg⟩ := exists_euclidean_gram_of_posSemidef hX
  let x : Fin k → EuclideanSpace ℝ V := g ∘ f
  have hunit (i : Fin k) : ⟪x i, x i⟫_ℝ = 1 := by
    have hi := hC (f i) (f i) (Or.inl rfl)
    rw [← hg] at hi
    simpa [x, A, signed_cycle_data, Matrix.gram_apply] using hi
  have hstep (i j : Fin k) (hij : i.val + 1 = j.val) : ⟪x i, x j⟫_ℝ = t := by
    have hh := (cycle_adj_iff_indices hk i j).mpr (Or.inl hij)
    have hne : f i ≠ f j := f.injective.ne ((SimpleGraph.cycleGraph k).ne_of_adj hh)
    have hePos : CycleAdjacent f (f i) (f j) := ⟨i, j, rfl, rfl, hh⟩
    have hnoWrap : ¬((f i = f ⟨0, by omega⟩ ∧ f j = f ⟨k - 1, by omega⟩) ∨
        (f j = f ⟨0, by omega⟩ ∧ f i = f ⟨k - 1, by omega⟩)) := by
      rintro (⟨h0, hl⟩ | ⟨h0, hl⟩)
      · have h0' : i.val = 0 := congrArg Fin.val (f.injective h0)
        have hl' : j.val = k - 1 := congrArg Fin.val (f.injective hl)
        omega
      · have h0' : j.val = 0 := congrArg Fin.val (f.injective h0)
        have hl' : i.val = k - 1 := congrArg Fin.val (f.injective hl)
        omega
    have hEq := hC (f i) (f j) (Or.inr (e.map_adj_iff.mpr hh))
    rw [← hg] at hEq
    simpa only [x, Function.comp_apply, A, signed_cycle_data, Matrix.of_apply, Matrix.gram_apply,
      if_neg hne, if_pos hePos, if_neg hnoWrap] using hEq
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨k - 1, by omega⟩
  have hclose : ⟪x i, x j⟫_ℝ = -t := by
    have hh : (SimpleGraph.cycleGraph k).Adj i j := (cycle_adj_iff_indices hk i j).mpr (by
      right; right; left; exact ⟨rfl, by dsimp [j]; omega⟩)
    have hne : f i ≠ f j := f.injective.ne ((SimpleGraph.cycleGraph k).ne_of_adj hh)
    have hCyc : CycleAdjacent f (f i) (f j) := ⟨i, j, rfl, rfl, hh⟩
    have hwrap : (f i = f ⟨0, by omega⟩ ∧ f j = f ⟨k - 1, by omega⟩) ∨
        (f j = f ⟨0, by omega⟩ ∧ f i = f ⟨k - 1, by omega⟩) := Or.inl ⟨rfl, rfl⟩
    have hEq := hC (f i) (f j) (Or.inr (e.map_adj_iff.mpr hh))
    rw [← hg] at hEq
    simpa only [x, Function.comp_apply, A, signed_cycle_data, Matrix.of_apply, Matrix.gram_apply,
      if_neg hne, if_pos hCyc, if_pos hwrap] using hEq
  have hd := signed_cycle_distance_bound hk x t ht₁.le hunit hstep hclose
  have hId : n ^ 2 * (2 - 2 * t) = 2 * t := by
    dsimp [t]
    field_simp
    ring
  change 2 + 2 * t ≤ n ^ 2 * (2 - 2 * t) at hd
  rw [hId] at hd
  linarith

end Obstruction

section ChordalEndpoints

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- “弦图的正性补全与最小秩”. Local clique positivity exactly characterizes
positive semidefinite completability, determines the minimum completion rank,
and gives strict positive definiteness when every clique is positive definite. -/
theorem chordal_completion (G : SimpleGraph V) (A : Matrix V V ℝ) (hA : A.IsSymm)
    (h : ChordalOn G Finset.univ) :
    let CliquesPSD := ∀ t : Finset V, G.IsClique (t : Set V) →
      (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosSemidef
    ((∃ X, X.PosSemidef ∧ Completes G A X) ↔ CliquesPSD) ∧
      (CliquesPSD → IsLeast ((fun X : Matrix V V ℝ => X.rank) '' {X | X.PosSemidef ∧ Completes G A X})
        (maximum_clique_rank G A)) ∧
      ((∀ t : Finset V, G.IsClique (t : Set V) →
        (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosDef) →
        ∃ X, X.PosDef ∧ Completes G A X) := by
  have hpe := (chordalOn_iff_perfect_elimination G Finset.univ).mp h
  have hmin := least_completion_rank_of_perfect_elimination G A hA hpe
  refine ⟨⟨?_, ?_⟩, hmin, exists_posDef_completion_of_perfect_elimination G A hA hpe⟩
  · rintro ⟨X, hX, hCX⟩
    exact (clique_conditions_of_posSemidef_completion G hX hCX).1
  · intro hl
    obtain ⟨X, ⟨hX, hCX⟩, _⟩ := (hmin hl).1
    exact ⟨X, hX, hCX⟩

/-- Chordality characterizes the universal completion guarantee for locally
positive definite specified data. -/
theorem chordal_iff_all_locally_posDef_completable (G : SimpleGraph V) :
    ChordalOn G Finset.univ ↔
      ∀ A : Matrix V V ℝ, A.IsSymm →
        (∀ t : Finset V, G.IsClique (t : Set V) →
          (A.submatrix (fun i : ↥t => i.val) (fun j : ↥t => j.val)).PosDef) →
        ∃ X, X.PosSemidef ∧ Completes G A X := by
  constructor
  · intro h A hA hl
    obtain ⟨X, hX, hCX⟩ := (chordal_completion G A hA h).2.2 hl
    exact ⟨X, hX.posSemidef, hCX⟩
  · intro h
    by_contra hno
    obtain ⟨A, hA, hl, hFail⟩ := nonchordal_has_locally_posDef_without_completion G hno
    exact hFail (h A hA hl)

end ChordalEndpoints

section SmallCompletions

private def correlation_pair (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

private theorem correlation_pair_posDef {r : ℝ} (hr : |r| < 1) : (correlation_pair r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [correlation_pair, Matrix.conjTranspose_apply]
  · intro x hx
    have hcoef : 0 < 1 - r ^ 2 := by
      have h := abs_lt.mp hr
      nlinarith [mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)]
    simp [correlation_pair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h => hx (by funext i; fin_cases i <;> assumption)
      simp [h1]
      exact h0 
    · nlinarith [sq_nonneg (x 0 + r * x 1), mul_pos hcoef (sq_pos_of_ne_zero h1)]

private def triangle_matrix (r s z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, z; r, 1, s; z, s, 1]

private def triangle_border_equiv : Unit ⊕ Fin 2 ≃ Fin 3 :=
  (Equiv.sumComm Unit (Fin 2)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finOneEquiv.symm).trans finSumFinEquiv)

private theorem triangle_matrix_border (r s z : ℝ) :
    (triangle_matrix r s z).submatrix triangle_border_equiv triangle_border_equiv =
      bordered_matrix 1 ![z, s] (correlation_pair r) := by
  ext i j
  cases i with
  | inl i =>
      cases i
      cases j with
      | inl j => cases j; rfl
      | inr j => fin_cases j <;> rfl
  | inr i =>
      cases j with
      | inl j => cases j; fin_cases i <;> rfl
      | inr j => fin_cases i <;> fin_cases j <;> rfl

private theorem triangle_schur_data (r s z : ℝ) (hr : |r| < 1) :
    let c : Fin 2 → ℝ := ![(z - r * s) / (1 - r ^ 2), (s - r * z) / (1 - r ^ 2)]
    correlation_pair r *ᵥ c = ![z, s] ∧
      1 - (![z, s] : Fin 2 → ℝ) ⬝ᵥ c = ((1 - r ^ 2) * (1 - s ^ 2) - (z - r * s) ^ 2) / (1 - r ^ 2) := by
  intro c
  have ha : 0 < 1 - r ^ 2 := by
    have h := abs_lt.mp hr
    nlinarith [mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)]
  constructor
  · funext i
    fin_cases i <;> simp [correlation_pair, c, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [ha.ne'] <;> ring
  · simp [c, dotProduct, Fin.sum_univ_succ]
    field_simp [ha.ne']
    ring

private theorem triangle_posSemidef_iff (r s z : ℝ) (hr : |r| < 1) :
    (triangle_matrix r s z).PosSemidef ↔ (z - r * s) ^ 2 ≤ (1 - r ^ 2) * (1 - s ^ 2) := by
  have ha : 0 < 1 - r ^ 2 := by
    have h := abs_lt.mp hr
    nlinarith [mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)]
  obtain ⟨hc, hd⟩ := triangle_schur_data r s z hr
  rw [← Matrix.posSemidef_submatrix_equiv triangle_border_equiv, triangle_matrix_border,
    bordered_posSemidef_iff_of_solution (correlation_pair_posDef hr).posSemidef hc, hd]
  rw [le_div_iff₀ ha, zero_mul, sub_nonneg]

private theorem rank_triangle_of_posSemidef (r s z : ℝ) (hr : |r| < 1) (h : (triangle_matrix r s z).PosSemidef) :
    (triangle_matrix r s z).rank = 2 + if (z - r * s) ^ 2 < (1 - r ^ 2) * (1 - s ^ 2) then 1 else 0 := by
  have ha : 0 < 1 - r ^ 2 := by
    have h := abs_lt.mp hr
    nlinarith [mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)]
  obtain ⟨hc, hd⟩ := triangle_schur_data r s z hr
  have hσ : 0 ≤ 1 - (![z, s] : Fin 2 → ℝ) ⬝ᵥ ![(z - r * s) / (1 - r ^ 2), (s - r * z) / (1 - r ^ 2)] :=
    (bordered_posSemidef_iff_of_solution (correlation_pair_posDef hr).posSemidef hc).mp
      (triangle_matrix_border r s z ▸ h.submatrix triangle_border_equiv)
  rw [← Matrix.rank_submatrix (triangle_matrix r s z) triangle_border_equiv triangle_border_equiv,
    triangle_matrix_border, rank_bordered_of_solution (correlation_pair_posDef hr).isHermitian hc hσ,
    Matrix.rank_of_isUnit _ (correlation_pair_posDef hr).isUnit, Fintype.card_fin, hd]
  simp only [div_pos_iff_of_pos_right ha, sub_pos]

private theorem product_interval {a b x : ℝ} (h : a ≤ b) :
    (x - a) * (x - b) ≤ 0 ↔ a ≤ x ∧ x ≤ b := by
  constructor
  · intro hp
    constructor
    · by_contra! hx
      exact (not_lt_of_ge hp) (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr (hx.trans_le h)))
    · by_contra! hx
      exact (not_lt_of_ge hp) (mul_pos (sub_pos.mpr (h.trans_lt hx)) (sub_pos.mpr hx))
  · rintro ⟨h₁, h₂⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) (sub_nonpos.mpr h₂)

private theorem product_interval_strict {a b x : ℝ} (h : a ≤ b) :
    (x - a) * (x - b) < 0 ↔ a < x ∧ x < b := by
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨sub_pos.mp h₁, sub_neg.mp h₂⟩
    · exact ((not_lt_of_ge h) ((sub_pos.mp h₂).trans (sub_neg.mp h₁))).elim
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨sub_pos.mpr h₁, sub_neg.mpr h₂⟩

/-- Exercise `ch29-ex01`: every allowed entry and both possible completion ranks
for the path with prescribed correlations `3/5` and `4/5`. -/
theorem three_vertex_path_interval_and_rank (z : ℝ) :
    let X := triangle_matrix (3 / 5) (4 / 5) z
    (X.PosSemidef ↔ 0 ≤ z ∧ z ≤ 24 / 25) ∧
      (X.PosSemidef → X.rank = if 0 < z ∧ z < 24 / 25 then 3 else 2) := by
  intro X
  have hr : |(3 / 5 : ℝ)| < 1 := by norm_num
  have heq : (z - (3 / 5 : ℝ) * (4 / 5)) ^ 2 - (1 - (3 / 5 : ℝ) ^ 2) * (1 - (4 / 5 : ℝ) ^ 2) =
      (z - 0) * (z - 24 / 25) := by ring
  have h₁ : (z - (3 / 5 : ℝ) * (4 / 5)) ^ 2 ≤ (1 - (3 / 5 : ℝ) ^ 2) * (1 - (4 / 5 : ℝ) ^ 2) ↔
      0 ≤ z ∧ z ≤ 24 / 25 := by rw [← sub_nonpos, heq, product_interval (by norm_num)]
  have h₂ : (z - (3 / 5 : ℝ) * (4 / 5)) ^ 2 < (1 - (3 / 5 : ℝ) ^ 2) * (1 - (4 / 5 : ℝ) ^ 2) ↔
      0 < z ∧ z < 24 / 25 := by rw [← sub_neg, heq, product_interval_strict (by norm_num)]
  refine ⟨(triangle_posSemidef_iff _ _ _ hr).trans h₁, fun hp => ?_⟩
  rw [show X.rank = 2 + if (z - (3 / 5 : ℝ) * (4 / 5)) ^ 2 < (1 - (3 / 5 : ℝ) ^ 2) * (1 - (4 / 5 : ℝ) ^ 2)
          then 1 else 0 from rank_triangle_of_posSemidef _ _ z hr hp]
  simp only [h₂]
  split <;> rfl

/-- Exercise `ch29-ex04`: the two triangle constraints on the same chord, and
their exact disjointness when `t > 1 / √2`. -/
theorem signed_four_cycle_chord_constraints (t z : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ((triangle_matrix t t z).PosSemidef ↔ 2 * t ^ 2 - 1 ≤ z ∧ z ≤ 1) ∧
      ((triangle_matrix (-t) t z).PosSemidef ↔ -1 ≤ z ∧ z ≤ 1 - 2 * t ^ 2) ∧
      (1 / √2 < t → ¬((triangle_matrix t t z).PosSemidef ∧ (triangle_matrix (-t) t z).PosSemidef)) := by
  have hs : 0 < 1 - t ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ht₁) (show 0 < 1 + t by linarith)]
  have hpos : (triangle_matrix t t z).PosSemidef ↔ 2 * t ^ 2 - 1 ≤ z ∧ z ≤ 1 := by
    rw [triangle_posSemidef_iff _ _ _ (by simpa [abs_of_pos ht₀] using ht₁), ← sub_nonpos,
      show (z - t * t) ^ 2 - (1 - t ^ 2) * (1 - t ^ 2) = (z - (2 * t ^ 2 - 1)) * (z - 1) by ring,
      product_interval (by linarith)]
  have hneg : (triangle_matrix (-t) t z).PosSemidef ↔ -1 ≤ z ∧ z ≤ 1 - 2 * t ^ 2 := by
    rw [triangle_posSemidef_iff _ _ _ (by simpa [abs_of_pos ht₀] using ht₁), ← sub_nonpos,
      show (z - -t * t) ^ 2 - (1 - (-t) ^ 2) * (1 - t ^ 2) = (z - (-1)) * (z - (1 - 2 * t ^ 2)) by ring,
      product_interval (by linarith)]
  refine ⟨hpos, hneg, ?_⟩
  intro hbig hboth
  have hsqrt : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsquare : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : 1 < t * √(2 : ℝ) := (div_lt_iff₀ hsqrt).mp hbig
  have hk₁ : 0 < t * √(2 : ℝ) - 1 := sub_pos.mpr hk
  have hk₂ : 0 < t * √(2 : ℝ) + 1 := by linarith
  have hh : 1 < (t * √(2 : ℝ)) ^ 2 := by nlinarith [mul_pos hk₁ hk₂]
  rw [mul_pow, hsquare] at hh
  linarith [(hpos.mp hboth.1).1, (hneg.mp hboth.2).2]

end SmallCompletions

section Examples

private theorem rank_principal_submatrix_le_of_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (f : κ → ι) :
    (A.submatrix f f).rank ≤ A.rank := by
  obtain ⟨x, rfl⟩ := exists_euclidean_gram_of_posSemidef hA
  change (Matrix.gram ℝ (x ∘ f)).rank ≤ (Matrix.gram ℝ x).rank
  rw [rank_gram_eq_finrank_span, rank_gram_eq_finrank_span]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- Exercise `ch29-ex02`: the duplicated unit vector gives a singular shared
block; the allowed missing entry is `[-1,1/2]`, with rank two at the endpoints
and rank three in the interior. -/
theorem singular_shared_edge_interval_and_rank (z : ℝ) :
    let X : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 1, 1 / 2, -1 / 2; 1, 1, 1 / 2, -1 / 2; 1 / 2, 1 / 2, 1, z; -1 / 2, -1 / 2, z, 1]
    (¬IsUnit (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ((!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1) ∧
      (X.PosSemidef ↔ -1 ≤ z ∧ z ≤ 1 / 2) ∧
      (X.PosSemidef → X.rank = if -1 < z ∧ z < 1 / 2 then 3 else 2) := by
  intro X
  let Y := triangle_matrix (1 / 2) (-1 / 2) z
  let f : Fin 4 → Fin 3 := ![1, 1, 0, 2]
  let g : Fin 3 → Fin 4 := ![2, 0, 3]
  have hX : X = Y.submatrix f f := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Y, f, triangle_matrix, Matrix.cons_val_two, Matrix.cons_val_three]
  have hY : Y = X.submatrix g g := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Y, g, triangle_matrix, Matrix.cons_val_two, Matrix.cons_val_three]
  have hPSD : X.PosSemidef ↔ Y.PosSemidef :=
    ⟨fun hx => hY.symm ▸ hx.submatrix g, fun hy => hX.symm ▸ hy.submatrix f⟩
  have hR (hx : X.PosSemidef) : X.rank = Y.rank := by
    have hy := hPSD.mp hx
    have hle := rank_principal_submatrix_le_of_posSemidef hy f
    have hge := rank_principal_submatrix_le_of_posSemidef hx g
    rw [← hX] at hle
    rw [← hY] at hge
    exact le_antisymm hle hge
  have hOne : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.vecMulVec (1 : Fin 2 → ℝ) 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec]
  have hRank : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    have hle : B.rank ≤ 1 := by
      change (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1
      rw [hOne]
      exact Matrix.rank_vecMulVec_le _ _
    have hne : B.rank ≠ 0 := by
      intro hz
      have hzero : B.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
      have hentry := congrFun (LinearMap.congr_fun hzero (Pi.single 0 1)) 0
      norm_num [B, Matrix.mulVec_single_one, Matrix.col] at hentry
    exact le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)
  have hNonunit : ¬ IsUnit (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro hInv
    have he := Matrix.rank_of_isUnit _ hInv
    rw [hRank, Fintype.card_fin] at he
    omega
  have hr : |(1 / 2 : ℝ)| < 1 := by norm_num
  have heq : (z - (1 / 2 : ℝ) * (-1 / 2)) ^ 2 - (1 - (1 / 2 : ℝ) ^ 2) * (1 - (-1 / 2 : ℝ) ^ 2) =
      (z - (-1)) * (z - 1 / 2) := by ring
  have h₁ : (z - (1 / 2 : ℝ) * (-1 / 2)) ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 2) * (1 - (-1 / 2 : ℝ) ^ 2) ↔
      -1 ≤ z ∧ z ≤ 1 / 2 := by rw [← sub_nonpos, heq, product_interval (by norm_num)]
  have h₂ : (z - (1 / 2 : ℝ) * (-1 / 2)) ^ 2 < (1 - (1 / 2 : ℝ) ^ 2) * (1 - (-1 / 2 : ℝ) ^ 2) ↔
      -1 < z ∧ z < 1 / 2 := by rw [← sub_neg, heq, product_interval_strict (by norm_num)]
  refine ⟨hNonunit, hRank, hPSD.trans ((triangle_posSemidef_iff _ _ _ hr).trans h₁), fun hx => ?_⟩
  rw [hR hx, rank_triangle_of_posSemidef _ _ _ hr (hPSD.mp hx)]
  simp only [h₂]
  split <;> rfl

/-- Exercise `ch29-ex03`: the diagonal-one four-cycle with three weights `9/10`
and closing weight `-9/10` is locally positive definite and has no PSD completion. -/
theorem four_cycle_nine_tenths_obstruction :
    let G := SimpleGraph.cycleGraph 4
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 9 / 10, 0, -9 / 10; 9 / 10, 1, 9 / 10, 0;
        0, 9 / 10, 1, 9 / 10; -9 / 10, 0, 9 / 10, 1]
    (∀ s : Finset (Fin 4), G.IsClique (s : Set (Fin 4)) →
      (A.submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).PosDef) ∧
      ¬∃ X, X.PosSemidef ∧ Completes G A X := by
  intro G A
  let f : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  have hf (i j : Fin 4) : CycleAdjacent f i j ↔ G.Adj i j := by
    constructor
    · rintro ⟨a, b, ha, hb, he⟩
      exact show G.Adj i j from ha ▸ hb ▸ he
    · exact fun e => ⟨i, j, rfl, rfl, e⟩
  have hA : A = signed_cycle_data (by decide : 4 ≤ 4) f (9 / 10) := by
    ext i j
    simp only [signed_cycle_data, Matrix.of_apply, hf, G, cycle_adj_iff_indices (by decide : 4 ≤ 4)]
    fin_cases i <;> fin_cases j <;> norm_num [A, f, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · intro s hs
    rw [hA]
    exact signed_cycle_data_posDef_on_clique G (by decide : 4 ≤ 4) SimpleGraph.Embedding.refl
      (by norm_num) (by norm_num) s hs
  · rintro ⟨X, hX, hC⟩
    obtain ⟨x, hx⟩ := exists_euclidean_gram_of_posSemidef hX
    have hunit (i : Fin 4) : ⟪x i, x i⟫_ℝ = 1 := by
      have hh := hC i i (Or.inl rfl)
      rw [← hx] at hh
      change ⟪x i, x i⟫_ℝ = A i i at hh
      fin_cases i <;> simpa [A, Matrix.cons_val_two, Matrix.cons_val_three] using hh
    have hstep (i j : Fin 4) (he : i.val + 1 = j.val) : ⟪x i, x j⟫_ℝ = 9 / 10 := by
      have hg : G.Adj i j := (cycle_adj_iff_indices (by decide : 4 ≤ 4) i j).mpr (Or.inl he)
      have hh := hC i j (Or.inr hg)
      rw [← hx] at hh
      change ⟪x i, x j⟫_ℝ = A i j at hh
      fin_cases i <;> fin_cases j <;> norm_num [Fin.val_natCast, Fin.val_mk] at he
      all_goals simpa [A, Matrix.cons_val_two, Matrix.cons_val_three] using hh
    have hw := hC 0 3 (Or.inr (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3))
    rw [← hx] at hw
    have hclose : ⟪x (0 : Fin 4), x (3 : Fin 4)⟫_ℝ = -(9 / 10) := by
      change ⟪x (0 : Fin 4), x (3 : Fin 4)⟫_ℝ = A 0 3 at hw
      rw [hw]
      norm_num [A, Matrix.cons_val_three]
    have hb := signed_cycle_distance_bound (by decide : 4 ≤ 4) x (9 / 10) (by norm_num) hunit hstep hclose
    norm_num at hb

end Examples

section Tree

variable {V : Type*} [DecidableEq V] [Fintype V]

private noncomputable def walk_sign {G : SimpleGraph V} (A : Matrix V V ℝ) {u v : V} : G.Walk u v → ℝ
  | .nil => 1
  | @SimpleGraph.Walk.cons _ _ a b _ _ p => Real.sign (A a b) * walk_sign A p

omit [DecidableEq V] [Fintype V] in
private theorem walk_sign_append {G : SimpleGraph V} (A : Matrix V V ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : walk_sign A (p.append q) = walk_sign A p * walk_sign A q := by
  induction p with
  | nil => simp [walk_sign]
  | cons h p ih => simp [walk_sign, ih, mul_assoc]

private theorem sign_sq_of_ne_zero {a : ℝ} (h : a ≠ 0) : (Real.sign a) ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero a h with hs | hs <;> norm_num [hs]

private theorem sign_mul_abs (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · simp [Real.sign_of_neg hn, abs_of_neg hn]
  · simp
  · simp [Real.sign_of_pos hp, abs_of_pos hp]

omit [DecidableEq V] [Fintype V] in
private theorem walk_sign_sq {G : SimpleGraph V} (A : Matrix V V ℝ)
    (hA : ∀ u v, G.Adj u v → A u v ≠ 0) {u v : V} (p : G.Walk u v) : (walk_sign A p) ^ 2 = 1 := by
  induction p with
  | nil => norm_num [walk_sign]
  | @cons a b c e p ih => simp [walk_sign, mul_pow, sign_sq_of_ne_zero (hA a b e), ih]

/-- Exercise `ch29-ex05`: root signs assigned along the unique tree paths
construct a rank-one Gram completion with all prescribed edge values. -/
theorem tree_rank_one_completion (G : SimpleGraph V) (hG : G.IsTree) (o : V)
    (A : Matrix V V ℝ) (hA : A.IsSymm) (hd : ∀ v, 0 < A v v)
    (he : ∀ u v, G.Adj u v → |A u v| = √(A u u * A v v)) :
    ∃ ε : V → ℝ, ε o = 1 ∧ (∀ v, (ε v) ^ 2 = 1) ∧
      (∀ u v, G.Adj u v → ε v = ε u * Real.sign (A u v)) ∧
      let x : V → ℝ := fun v => ε v * √(A v v)
      let X := Matrix.vecMulVec x x
      X.PosSemidef ∧ Completes G A X ∧ X.rank = 1 := by
  classical
  have hne (u v) (h : G.Adj u v) : A u v ≠ 0 := by
    intro heq
    have hx := he u v h
    rw [heq, abs_zero] at hx
    exact (Real.sqrt_pos.2 (mul_pos (hd u) (hd v))).ne' hx.symm
  choose p hp using fun v => (hG.existsUnique_path o v).exists
  let ε (v : V) := walk_sign A (p v)
  have hp0 : p o = .nil := (hG.existsUnique_path o o).unique (hp o) SimpleGraph.Walk.IsPath.nil
  have hroot : ε o = 1 := by
    change walk_sign A (p o) = 1
    rw [hp0]
    rfl
  have hsq (v) : ε v ^ 2 = 1 := walk_sign_sq A hne (p v)
  have hrec (u v) (e : G.Adj u v) : ε v = ε u * Real.sign (A u v) := by
    by_cases hm : v ∈ (p u).support
    · have htake : (p u).takeUntil v hm = p v :=
        (hG.existsUnique_path o v).unique ((hp u).takeUntil hm) (hp v)
      have hdrop : (p u).dropUntil v hm = e.symm.toWalk :=
        (hG.existsUnique_path v u).unique ((hp u).dropUntil hm) (SimpleGraph.Walk.IsPath.of_adj e.symm)
      have hstep : ε u = ε v * Real.sign (A v u) := by
        change walk_sign A (p u) = _
        rw [← SimpleGraph.Walk.take_spec (p u) hm, walk_sign_append, htake, hdrop]
        simp [ε, walk_sign]
      rw [hstep, hA.apply u v, mul_assoc, ← pow_two, sign_sq_of_ne_zero (hne u v e), mul_one]
    · have hpath : p v = (p u).concat e :=
        (hG.existsUnique_path o v).unique (hp v) ((hp u).concat hm e)
      change walk_sign A (p v) = _
      rw [hpath, SimpleGraph.Walk.concat_eq_append, walk_sign_append]
      simp [ε, walk_sign]
  refine ⟨ε, hroot, hsq, hrec, ?_⟩
  intro x X
  have hxdiag (v : V) : x v * x v = A v v := by
    change (ε v * √(A v v)) * (ε v * √(A v v)) = A v v
    calc
      _ = ε v ^ 2 * (√(A v v)) ^ 2 := by ring
      _ = _ := by rw [hsq, Real.sq_sqrt (hd v).le, one_mul]
  have hxedge (u v : V) (e : G.Adj u v) : x u * x v = A u v := by
    change (ε u * √(A u u)) * (ε v * √(A v v)) = A u v
    rw [hrec u v e]
    calc
      _ = ε u ^ 2 * (Real.sign (A u v) * (√(A u u) * √(A v v))) := by ring
      _ = _ := by rw [hsq, one_mul, ← Real.sqrt_mul (hd u).le, ← he u v e, sign_mul_abs]
  have hGram : Matrix.gram ℝ x = X := by
    ext i j
    change x j * x i = x i * x j
    exact mul_comm _ _
  have hX : X.PosSemidef := hGram ▸ Matrix.posSemidef_gram ℝ x
  use hX
  constructor
  · intro i j hij
    rcases hij with rfl | e
    · exact hxdiag i
    · exact hxedge i j e
  · have hrank : X.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hnonzero : X.rank ≠ 0 := by
      intro hz
      have hzero : X.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
      have hentry := congrFun (LinearMap.congr_fun hzero (Pi.single o 1)) o
      have hd' : X o o = 0 := by simpa [Matrix.mulVec_single_one, Matrix.col] using hentry
      exact (hd o).ne' ((hxdiag o).symm.trans hd')
    omega

end Tree

end MathLibrary.LinearAlgebra.ChordalCompletion
