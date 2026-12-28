import MathLibrary.Topology.PrunedTreeCompactness
import MathLibrary.Topology.BaireSpaceStructure
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Disjointed

/-!
# Closed Baire tree representations of zero-dimensional Polish spaces

We encode a nonempty complete separable clopen-basis space by its
memberships in a sequence of countable clopen partitions whose diameters
tend to zero. Unlike the nested-partition proof in the textbook, these
partitions need not refine each other: the tree of realized finite
addresses imposes compatibility. Completeness proves that every
compatible infinite address is realized, and shrinking diameter proves
the actual inverse is continuous. The standard product topology is used.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped Function
open MathLibrary.Topology.ClosedPrefixTrees
open MathLibrary.Topology.PrunedTreeCompactness

namespace MathLibrary.Topology.ZeroDimensionalPolishTree

section Metric

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
  (hZ : IsTopologicalBasis {U : Set X | IsClopen U})

include hZ in
private theorem exists_small_partition {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ → Set X, (∀ k, IsClopen (P k) ∧ Bornology.IsBounded (P k) ∧
      Metric.diam (P k) < ε) ∧ Pairwise (Disjoint on P) ∧ (⋃ k, P k) = univ := by
  classical
  let r := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hChoose (x : X) : ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ U ⊆ ball x r :=
    hZ.mem_nhds_iff.mp (ball_mem_nhds _ hr)
  choose U hUcl hxU hUsub using hChoose
  have hc : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hxU x⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U (fun x => (hUcl x).isOpen) hc
  let W : ℕ → Set X := fun n => U (f n)
  let P : ℕ → Set X := disjointed W
  have hPsub (n : ℕ) : P n ⊆ ball (f n) r := (disjointed_subset W n).trans (hUsub _)
  refine ⟨P, ?_, disjoint_disjointed W, ?_⟩
  · intro n
    have hcl : IsClopen (P n) := by
      rw [show P n = disjointed W n from rfl, disjointed_apply]
      change IsClopen (W n \ (Finset.Iio n).sup W)
      rw [Finset.sup_eq_iSup]
      exact (hUcl (f n)).diff (isClopen_biUnion_finset (fun i _ => hUcl (f i)))
    refine ⟨hcl, isBounded_ball.subset (hPsub n), ?_⟩
    have hdiam := (Metric.diam_mono (hPsub n) isBounded_ball).trans (Metric.diam_ball hr.le)
    dsimp [r] at hdiam
    linarith
  · rw [show (⋃ n, P n) = ⋃ n, W n from iUnion_disjointed]
    exact le_antisymm (subset_univ _) hf

private noncomputable def part (n : ℕ) : ℕ → Set X :=
  Classical.choose (exists_small_partition hZ (ε := (1/2 : ℝ)^n) (by positivity))

private theorem part_spec (n : ℕ) :
    (∀ k, IsClopen (part hZ n k) ∧ Bornology.IsBounded (part hZ n k) ∧
      Metric.diam (part hZ n k) < (1/2 : ℝ)^n) ∧
      Pairwise (Disjoint on part hZ n) ∧ (⋃ k, part hZ n k) = univ :=
  Classical.choose_spec (exists_small_partition hZ (ε := (1/2 : ℝ)^n) (by positivity))

private theorem exists_cell (x : X) (n : ℕ) : ∃ k, x ∈ part hZ n k := by
  have hx : x ∈ ⋃ k, part hZ n k := by rw [(part_spec hZ n).2.2]; trivial
  exact mem_iUnion.mp hx

/-- One label per small clopen partition. Empty partition members are never used. -/
private noncomputable def code (x : X) (n : ℕ) : ℕ := Classical.choose (exists_cell hZ x n)

private theorem code_mem (x : X) (n : ℕ) : x ∈ part hZ n (code hZ x n) :=
  Classical.choose_spec (exists_cell hZ x n)

private theorem code_eq_iff (x : X) (n k : ℕ) :
    code hZ x n = k ↔ x ∈ part hZ n k := by
  constructor
  · rintro rfl
    exact code_mem hZ x n
  · intro hx
    by_contra hn
    exact Set.disjoint_left.mp ((part_spec hZ n).2.1 hn) (code_mem hZ x n) hx

private theorem code_continuous : Continuous (code hZ) := by
  apply continuous_pi
  intro n
  apply continuous_discrete_rng.mpr
  intro k
  have he : (fun x => code hZ x n) ⁻¹' {k} = part hZ n k := by
    ext x
    exact code_eq_iff hZ x n k
  rw [he]
  exact ((part_spec hZ n).1 k).1.isOpen

private theorem dist_lt_of_code_eq (x y : X) (n : ℕ)
    (h : code hZ x n = code hZ y n) : dist x y < (1/2 : ℝ)^n := by
  have hy : y ∈ part hZ n (code hZ x n) := h.symm ▸ code_mem hZ y n
  have hs := (part_spec hZ n).1 (code hZ x n)
  exact (dist_le_diam_of_mem hs.2.1 (code_mem hZ x n) hy).trans_lt hs.2.2

private theorem code_injective : Function.Injective (code hZ) := by
  intro x y hxy
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hne) (by norm_num : (1/2 : ℝ) < 1)
  exact (lt_irrefl _ ((dist_lt_of_code_eq hZ x y n (congrFun hxy n)).trans hn))

private theorem code_isEmbedding : IsEmbedding (code hZ) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    ((code_continuous hZ).tendsto x).le_comap ?_), code_injective hZ⟩
  intro U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  let V : Set (ℕ → ℕ) := (fun ω => ω n) ⁻¹' {code hZ x n}
  have hV : IsOpen V := (isOpen_discrete _).preimage (continuous_apply n)
  refine Filter.mem_comap.mpr ⟨V,hV.mem_nhds (by simp [V]),?_⟩
  intro y hy
  change code hZ y n = code hZ x n at hy
  exact hball (mem_ball.mpr ((dist_lt_of_code_eq hZ y x n hy).trans hn))

variable [CompleteSpace X]

private theorem code_closed_range : IsClosed (range (code hZ)) := by
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm _ subset_closure
  intro ω hω
  have hbranch := (branches_treeOfSet (range (code hZ))).symm ▸ hω
  have hchoose (n : ℕ) : ∃ x : X, word (code hZ x) (n+1) = word ω (n+1) := by
    obtain ⟨_,hw,⟨x,rfl⟩⟩ := hbranch (n+1)
    refine ⟨x, ?_⟩
    change word (code hZ x) (word ω (n+1)).length = word ω (n+1) at hw
    simpa only [word_length] using hw
  choose u hu using hchoose
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hi' := word_eq_word.mp (hu i) N (by omega)
    have hj' := word_eq_word.mp (hu j) N (by omega)
    exact (dist_lt_of_code_eq hZ (u i) (u j) N (hi'.trans hj'.symm)).trans hN
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x, funext (fun n => ?_)⟩
  have hev : (fun m => code hZ (u m) n) =ᶠ[atTop] (fun _ => ω n) :=
    (eventually_ge_atTop n).mono (fun m hm => word_eq_word.mp (hu m) n (by omega))
  have ht : Tendsto (fun m => code hZ (u m) n) atTop (𝓝 (code hZ x n)) :=
    ((continuous_apply n).comp (code_continuous hZ)).continuousAt.tendsto.comp hx
  exact tendsto_nhds_unique ht (hev.tendsto)

include hZ in
/-- Math Workspace anchor: h-2b1658b9632dd702 the code is an actual closed embedding into the standard Baire topology. -/
theorem exists_closedEmbedding_ofMetric : ∃ f : X → ℕ → ℕ, IsClosedEmbedding f :=
  ⟨code hZ, ⟨code_isEmbedding hZ, code_closed_range hZ⟩⟩

end Metric

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

/-- Math Workspace anchor: h-2b1658b9632dd702 any nonempty zero-dimensional Polish space admits a genuine closed Baire embedding. -/
theorem exists_closedEmbedding [PolishSpace X]
    (hZ : IsTopologicalBasis {U : Set X | IsClopen U}) :
    ∃ f : X → ℕ → ℕ, IsClosedEmbedding f := by
  letI := upgradeIsCompletelyMetrizable X
  exact exists_closedEmbedding_ofMetric hZ

/-- Math Workspace anchor: h-2b1658b9632dd702 the full closed-subspace characterization, using the given topologies. -/
theorem closed_baire_characterization :
    (PolishSpace X ∧ IsTopologicalBasis {U : Set X | IsClopen U}) ↔
      ∃ F : Set (ℕ → ℕ), F.Nonempty ∧ IsClosed F ∧ Nonempty (X ≃ₜ F) := by
  constructor
  · rintro ⟨hP,hZ⟩
    letI : PolishSpace X := hP
    obtain ⟨f,hf⟩ := exists_closedEmbedding hZ
    exact ⟨range f, range_nonempty _, hf.isClosed_range, ⟨hf.isEmbedding.toHomeomorph⟩⟩
  · rintro ⟨F,hF,hFc,⟨e⟩⟩
    haveI : IsCompletelyMetrizableSpace (ℕ → ℕ) :=
      ⟨⟨BaireSpaceStructure.baireMetric,rfl,BaireSpaceStructure.baireMetric_complete⟩⟩
    haveI : PolishSpace (ℕ → ℕ) := inferInstance
    let f : X → ℕ → ℕ := Subtype.val ∘ e
    have hf : IsClosedEmbedding f := hFc.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
    refine ⟨hf.polishSpace, ?_⟩
    apply (BaireSpaceStructure.cylinder_clopen_basis.isInducing hf.isEmbedding.isInducing).of_isOpen_of_subset
      (fun _ hU => hU.isOpen)
    rintro _ ⟨U,hU,rfl⟩
    exact hU.preimage hf.continuous

/-- Math Workspace anchor: h-2b1658b9632dd702 the closed subset is moreover the exact branch space of a nonempty pruned tree. -/
theorem exists_prunedTree_homeomorph [PolishSpace X]
    (hZ : IsTopologicalBasis {U : Set X | IsClopen U}) :
    ∃ T : PrefixTree, Pruned T ∧ Nonempty (X ≃ₜ branches T) := by
  obtain ⟨F,hFn,hFc,⟨e⟩⟩ := closed_baire_characterization.mp ⟨inferInstance,hZ⟩
  let T := treeOfSet F
  have hbranches : branches T = F := (branches_treeOfSet F).trans hFc.closure_eq
  have hnonempty : T.nodes.Nonempty := by
    obtain ⟨x,hx⟩ := hFn
    exact ⟨word x 0, (subset_branches_treeOfSet F hx) 0⟩
  have hpruned : Pruned T := (pruned_iff_realized T hnonempty).mpr (by
    intro s hs
    obtain ⟨x,hw,hx⟩ := hs
    exact ⟨x,hbranches.symm ▸ hx,hw⟩)
  exact ⟨T,hpruned,⟨e.trans (Homeomorph.setCongr hbranches.symm)⟩⟩

end MathLibrary.Topology.ZeroDimensionalPolishTree
