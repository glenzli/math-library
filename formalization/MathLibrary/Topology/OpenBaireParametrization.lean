import MathLibrary.Topology.PrunedTreeCompactness
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Lindelof

/-!
# Open Baire parametrizations of nonempty Polish spaces

Use the textbook's open, closure-buffered cover scheme, with all labels
defined even for finite subcovers (repetitions are allowed). Reuse
Mathlib's CantorScheme for totality and continuity; the additional
point-dependent pruned tree proves the exact image of every ordinary
finite-word cylinder. Openness and the quotient conclusion follow.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped ENNReal
open MathLibrary.Topology.ClosedPrefixTrees
open MathLibrary.Topology.PrunedTreeCompactness

namespace MathLibrary.Topology.OpenBaireParametrization

section Metric

variable {X : Type*} [MetricSpace X] [SeparableSpace X]

/-- The open small cover with a strict closure buffer; a countable
enumeration may repeat its nonempty members. -/
theorem exists_buffered_open_cover {U : Set X} (hU : IsOpen U) (hUn : U.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set X, (∀ k, (V k).Nonempty ∧ IsOpen (V k) ∧
      closure (V k) ⊆ U ∧ Bornology.IsBounded (closure (V k)) ∧
      Metric.diam (closure (V k)) < ε) ∧ (⋃ k, V k) = U := by
  classical
  have hChoose (x : U) : ∃ r > 0, closure (ball x.val r) ⊆ U ∧
      Bornology.IsBounded (closure (ball x.val r)) ∧ Metric.diam (closure (ball x.val r)) < ε := by
    obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds x.property)
    let r := min R ε / 4
    have hr : 0 < r := div_pos (lt_min hR hε) (by norm_num)
    have hrR : r < R := by dsimp [r]; linarith [min_le_left R ε, lt_min hR hε]
    have hrε : 2*r < ε := by dsimp [r]; linarith [min_le_right R ε, lt_min hR hε]
    refine ⟨r,hr,?_,isBounded_closedBall.subset closure_ball_subset_closedBall,?_⟩
    · exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball hrR).trans hsub)
    · exact ((Metric.diam_mono closure_ball_subset_closedBall isBounded_closedBall).trans
        (Metric.diam_closedBall hr.le)).trans_lt hrε
  choose r hr hc hb hd using hChoose
  let V : U → Set X := fun x => ball x.val (r x)
  have hcov : U ⊆ ⋃ x : U, V x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  letI : Nonempty U := hUn.to_subtype
  obtain ⟨g,hg⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover V
      (fun _ => isOpen_ball) hcov
  refine ⟨fun k => V (g k), fun k => ⟨⟨(g k).val,mem_ball_self (hr (g k))⟩,
    isOpen_ball,hc (g k),hb (g k),hd (g k)⟩,?_⟩
  exact le_antisymm (iUnion_subset fun k => subset_closure.trans (hc (g k))) hg

variable [Nonempty X]

private abbrev Node (X : Type*) [TopologicalSpace X] := {U : Set X // U.Nonempty ∧ IsOpen U}

private noncomputable def cover (U : Node X) (n : ℕ) : ℕ → Set X :=
  Classical.choose (exists_buffered_open_cover U.property.2 U.property.1
    (ε := (1/2 : ℝ)^(n+1)) (by positivity))

omit [Nonempty X] in
private theorem cover_spec (U : Node X) (n : ℕ) :
    (∀ k, (cover U n k).Nonempty ∧ IsOpen (cover U n k) ∧
      closure (cover U n k) ⊆ U.val ∧ Bornology.IsBounded (closure (cover U n k)) ∧
      Metric.diam (closure (cover U n k)) < (1/2 : ℝ)^(n+1)) ∧
      (⋃ k, cover U n k) = U.val :=
  Classical.choose_spec (exists_buffered_open_cover U.property.2 U.property.1
    (ε := (1/2 : ℝ)^(n+1)) (by positivity))

private noncomputable def treeNode : List ℕ → Node X
  | [] => ⟨univ,univ_nonempty,isOpen_univ⟩
  | k :: s => ⟨cover (treeNode s) s.length k,
         (cover_spec (treeNode s) s.length).1 k |>.1,
         (cover_spec (treeNode s) s.length).1 k |>.2.1⟩

private noncomputable def revScheme (s : List ℕ) : Set X := (treeNode s).val

private theorem revScheme_child (s : List ℕ) (k : ℕ) :
    revScheme (X := X) (k :: s) = cover (treeNode s) s.length k := rfl

private theorem revScheme_open (s : List ℕ) : IsOpen (revScheme (X := X) s) :=
  (treeNode s).property.2

private theorem revScheme_nonempty (s : List ℕ) : (revScheme (X := X) s).Nonempty :=
  (treeNode s).property.1

private theorem revScheme_union (s : List ℕ) : (⋃ k, revScheme (X := X) (k::s)) = revScheme s := by
  simp only [revScheme_child]
  exact (cover_spec (treeNode s) s.length).2

private theorem revScheme_buffer : CantorScheme.ClosureAntitone (revScheme (X := X)) := by
  intro s k
  exact (cover_spec (treeNode s) s.length).1 k |>.2.2.1

private theorem revScheme_small (s : List ℕ) (k : ℕ) :
    Bornology.IsBounded (closure (revScheme (X := X) (k::s))) ∧
      Metric.diam (closure (revScheme (X := X) (k::s))) < (1/2 : ℝ)^(s.length+1) :=
  (cover_spec (treeNode s) s.length).1 k |>.2.2.2

private theorem revScheme_vanishing : CantorScheme.VanishingDiam (revScheme (X := X)) := by
  intro ω
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N,hN⟩ := (ENNReal.tendsto_atTop_zero.mp
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0∞)) (by norm_num))) ε hε
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsmall := revScheme_small (X := X) (PiNat.res ω m) (ω m)
  rw [PiNat.res_length] at hsmall
  rw [PiNat.res_succ]
  have hbound : Metric.ediam (revScheme (X := X) (ω m :: PiNat.res ω m)) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(m+1)) :=
    Metric.ediam_le_of_forall_dist_le fun x hx y hy =>
      (Metric.dist_le_diam_of_mem hsmall.1 (subset_closure hx) (subset_closure hy)).trans hsmall.2.le
  rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2 : ℝ))] at hbound
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hbound
  exact hbound.trans (hN (m+1) (by omega))

/-- Open cover scheme expressed in ordinary (not reversed) finite-word order. -/
noncomputable def openScheme (s : List ℕ) : Set X := revScheme s.reverse

theorem openScheme_root : openScheme (X := X) [] = univ := rfl

theorem openScheme_open (s : List ℕ) : IsOpen (openScheme (X := X) s) :=
  revScheme_open _

theorem openScheme_nonempty (s : List ℕ) : (openScheme (X := X) s).Nonempty :=
  revScheme_nonempty _

theorem openScheme_union (s : List ℕ) :
    (⋃ k, openScheme (X := X) (s ++ [k])) = openScheme s := by
  simpa only [openScheme, List.reverse_append, List.reverse_singleton, List.singleton_append]
    using revScheme_union (X := X) s.reverse

theorem openScheme_buffer (s : List ℕ) (k : ℕ) :
    closure (openScheme (X := X) (s ++ [k])) ⊆ openScheme s := by
  simpa only [openScheme, List.reverse_append, List.reverse_singleton, List.singleton_append]
    using revScheme_buffer (X := X) s.reverse k

theorem openScheme_small (s : List ℕ) (k : ℕ) :
    Bornology.IsBounded (closure (openScheme (X := X) (s ++ [k]))) ∧
      Metric.diam (closure (openScheme (X := X) (s ++ [k]))) < (1/2 : ℝ)^(s.length+1) := by
  simpa only [openScheme, List.reverse_append, List.reverse_singleton, List.singleton_append, List.length_reverse]
    using revScheme_small (X := X) s.reverse k

private theorem revScheme_append_subset (u v : List ℕ) :
    revScheme (X := X) (u ++ v) ⊆ revScheme v := by
  induction u with
  | nil => simp
  | cons k u ih =>
    exact ((revScheme_buffer (X := X)).antitone _ _).trans ih

private def pointTree (y : X) : PrefixTree where
  nodes := {s | y ∈ openScheme s}
  prefix_closed := by
    intro s t hst ht
    obtain ⟨u,rfl⟩ := hst
    change y ∈ openScheme (s ++ u) at ht
    change y ∈ openScheme s
    rw [openScheme, List.reverse_append] at ht
    exact revScheme_append_subset u.reverse s.reverse ht

private theorem pointTree_pruned (y : X) : Pruned (pointTree y) := by
  refine ⟨⟨[],by change y ∈ openScheme []; rw [openScheme_root]; trivial⟩,?_⟩
  intro s hs
  change y ∈ openScheme s at hs
  rw [← openScheme_union s] at hs
  obtain ⟨k,hk⟩ := mem_iUnion.mp hs
  exact ⟨k,hk⟩

variable [CompleteSpace X]

private theorem revScheme_total :
    (CantorScheme.inducedMap (revScheme (X := X))).1 = univ :=
  (revScheme_buffer (X := X)).map_of_vanishingDiam (revScheme_vanishing (X := X)) (revScheme_nonempty (X := X))

/-- Math Workspace anchor: h-550bcee9b8a34dc0 total branch limit with the closure buffer guaranteeing membership
in the open nodes, not merely their closures. -/
noncomputable def parametrization (ω : ℕ → ℕ) : X :=
  (CantorScheme.inducedMap (revScheme (X := X))).2
    ⟨ω, (revScheme_total (X := X)).symm ▸ mem_univ ω⟩

theorem parametrization_mem (ω : ℕ → ℕ) (n : ℕ) :
    parametrization (X := X) ω ∈ openScheme (word ω n) := by
  simpa only [openScheme, word, List.reverse_reverse] using
    CantorScheme.map_mem (A := revScheme (X := X))
      ⟨ω, (revScheme_total (X := X)).symm ▸ mem_univ ω⟩ n

private theorem parametrization_eq_of_mem (ω : ℕ → ℕ) (y : X)
    (hy : ∀ n, y ∈ openScheme (word ω n)) : parametrization (X := X) ω = y := by
  by_contra h
  obtain ⟨n, hn⟩ := (revScheme_vanishing (X := X)).dist_lt _ (dist_pos.mpr h) ω
  have h₁ := parametrization_mem (X := X) ω n
  have h₂ := hy n
  simp only [openScheme, word, List.reverse_reverse] at h₁ h₂
  exact (lt_irrefl _) (hn _ h₁ _ h₂)


/-- Math Workspace anchor: h-550bcee9b8a34dc0 the actual nested closures have precisely one common point. -/
theorem closure_inter_eq_singleton (ω : ℕ → ℕ) :
    (⋂ n, closure (openScheme (X := X) (word ω n))) =
      {parametrization (X := X) ω} := by
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    symm
    apply parametrization_eq_of_mem ω y
    intro n
    have hnext := mem_iInter.mp hy (n+1)
    rw [word_succ] at hnext
    exact openScheme_buffer (word ω n) (ω n) hnext
  · rintro rfl
    exact mem_iInter.mpr (fun n => subset_closure (parametrization_mem ω n))

/-- The shrinkage assertion concerns positive-length prefixes; the root
can be unbounded. -/
theorem parametrization_dist_lt_of_word_eq (ω τ : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (h : word ω n = word τ n) :
    dist (parametrization (X := X) ω) (parametrization (X := X) τ) < (1/2 : ℝ)^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hω := parametrization_mem (X := X) ω (m+1)
  have hτ := parametrization_mem (X := X) τ (m+1)
  rw [← h, word_succ] at hτ
  rw [word_succ] at hω
  have hs := openScheme_small (X := X) (word ω m) (ω m)
  rw [word_length] at hs
  exact (dist_le_diam_of_mem hs.1 (subset_closure hω) (subset_closure hτ)).trans_lt hs.2

/-- Math Workspace anchor: h-550bcee9b8a34dc0 the exact image of every actual finite-word cylinder. -/
theorem parametrization_image_wordCylinder (s : List ℕ) :
    parametrization (X := X) '' wordCylinder s = openScheme s := by
  apply le_antisymm
  · rintro _ ⟨ω,hω,rfl⟩
    change word ω s.length = s at hω
    rw [← hω]
    exact parametrization_mem ω s.length
  · intro y hy
    obtain ⟨ω,hω,hw⟩ := exists_branch_prefix (pointTree y) (pointTree_pruned y) s hy
    exact ⟨ω,hw,parametrization_eq_of_mem ω y hω⟩

theorem parametrization_continuous : Continuous (parametrization (X := X)) :=
  (revScheme_vanishing (X := X)).map_continuous.comp
    (continuous_id.subtype_mk (fun ω => (revScheme_total (X := X)).symm ▸ mem_univ ω))

theorem parametrization_surjective : Function.Surjective (parametrization (X := X)) := by
  intro y
  have hy : y ∈ openScheme (X := X) [] := by rw [openScheme_root]; trivial
  rw [← parametrization_image_wordCylinder] at hy
  obtain ⟨ω,_,he⟩ := hy
  exact ⟨ω,he⟩

theorem parametrization_isOpenMap : IsOpenMap (parametrization (X := X)) := by
  apply (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).isOpenMap_iff.mpr
  rintro _ ⟨ω,n,rfl⟩
  rw [← wordCylinder_eq_cylinder, parametrization_image_wordCylinder]
  exact openScheme_open _

theorem parametrization_isQuotientMap : IsQuotientMap (parametrization (X := X)) :=
  parametrization_isOpenMap.isQuotientMap parametrization_continuous parametrization_surjective

end Metric

/-- Math Workspace anchor: h-550bcee9b8a34dc0 every nonempty Polish space is the continuous open surjective image
of Baire space in its given topology. -/
theorem exists_open_baire_parametrization (X : Type*) [TopologicalSpace X] [PolishSpace X] [Nonempty X] :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧ IsQuotientMap f := by
  letI := upgradeIsCompletelyMetrizable X
  exact ⟨parametrization, parametrization_continuous, parametrization_isOpenMap,
    parametrization_surjective, parametrization_isQuotientMap⟩

end MathLibrary.Topology.OpenBaireParametrization
