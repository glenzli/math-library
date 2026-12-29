import MathLibrary.AnalyticCombinatorics.UnicyclicFixedShort
import MathLibrary.AnalyticCombinatorics.UnicyclicFour

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter SimpleGraph Asymptotics
open scoped Classical Topology
noncomputable section
variable {V : Type}

/-- The true ratio of labelled connected unicyclic graphs to labelled trees. Math Workspace anchor: h-c8d862011a089921 -/
def unicyclicTreeCountRatio (n : ℕ) : ℝ :=
  (Nat.card (UnicyclicGraph (Fin n)):ℝ)/(labelledTreeCount n:ℝ)

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreeCountRatio_exact (n : ℕ) (hn : 3≤n) :
    unicyclicTreeCountRatio n=(n:ℝ)*unicyclicLengthNormalizer n/2 := by
  have hnR : 0<(n:ℝ) := by positivity
  rw [unicyclicTreeCountRatio,unicyclicLengthNormalizer_graph_count,cayley_unrooted n (by omega),
    Nat.cast_pow,show n-1=n-2+1 by omega,pow_succ]
  field_simp

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreeCountRatio_power (n : ℕ) (hn : 0<n) :
    (n:ℝ)^(3/2:ℝ)=(n:ℝ)*Real.sqrt (n:ℝ) := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,Real.sqrt_eq_rpow]

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreeCountRatio_limit :
    Tendsto (fun n : ℕ => unicyclicTreeCountRatio n/(n:ℝ)^(3/2:ℝ)) atTop
      (𝓝 (Real.sqrt (Real.pi/8))) := by
  have h := unicyclicLengthNormalizer_limit.div_const 2
  have he : Real.sqrt (Real.pi/2)/2=Real.sqrt (Real.pi/8) := by
    rw [show Real.pi/2=4*(Real.pi/8) by ring,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
      show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hnR : 0<(n:ℝ) := by positivity
  rw [unicyclicTreeCountRatio_exact n hn,unicyclicTreeCountRatio_power n (by omega)]
  field_simp

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreeCountRatio_asymptotic :
    unicyclicTreeCountRatio ~[atTop]
      (fun n : ℕ => Real.sqrt (Real.pi/8)*(n:ℝ)^(3/2:ℝ)) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
  · have h := unicyclicTreeCountRatio_limit.div_const (Real.sqrt (Real.pi/8))
    have hpos : 0<Real.sqrt (Real.pi/8) := by positivity
    rw [div_self hpos.ne'] at h
    apply h.congr'
    exact Filter.Eventually.of_forall fun n => by dsimp; ring
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    positivity

/-- Real spanning subtrees, on precisely the same labels. Math Workspace anchor: h-c8d862011a089921 -/
def UnicyclicSpanningTree (G : UnicyclicGraph V) :=
  {T : LabelledTree V // T.val≤G.val}

/-- Deleting an actual unoriented cycle edge gives a spanning tree. Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclic_deleteEdge_isTree [Fintype V] (G : UnicyclicGraph V)
    (e : (cycleEdgesGraph G.val).edgeSet) : (G.val.deleteEdges {e.val}).IsTree := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact unicyclic_delete_isTree G he

/-- Math Workspace anchor: h-c8d862011a089921 -/
def unicyclicDeleteAsSpanningTree [Fintype V] (G : UnicyclicGraph V)
    (e : (cycleEdgesGraph G.val).edgeSet) : UnicyclicSpanningTree G :=
  ⟨⟨G.val.deleteEdges {e.val},unicyclic_deleteEdge_isTree G e⟩,G.val.deleteEdges_le _⟩

/-- Connectedness of a genuine deleted subgraph means the missing original
edge was a nonbridge, hence lies on the unique cycle. Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclic_missingEdge_onCycle (G : UnicyclicGraph V) (e : Sym2 V)
    (he : e∈G.val.edgeSet) (hc : (G.val.deleteEdges {e}).Connected) :
    e∈(cycleEdgesGraph G.val).edgeSet := by
  apply (cycleEdgesGraph_mem_iff G.val e).2
  refine ⟨he,?_⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro hb
    exact (isBridge_iff.mp hb).2 (hc a b)

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicDeleteAsSpanningTree_injective [Fintype V] (G : UnicyclicGraph V) :
    Function.Injective (unicyclicDeleteAsSpanningTree G) := by
  intro e f h
  apply Subtype.ext
  have hg : G.val.deleteEdges {e.val}=G.val.deleteEdges {f.val} :=
    congrArg (fun T : UnicyclicSpanningTree G => T.val.val) h
  by_contra hn
  have hfG := ((cycleEdgesGraph_mem_iff G.val f.val).1 f.prop).1
  have hmem : f.val∈(G.val.deleteEdges {e.val}).edgeSet := by
    rw [edgeSet_deleteEdges]
    exact ⟨hfG,by simpa using Ne.symm hn⟩
  rw [hg,edgeSet_deleteEdges] at hmem
  exact hmem.2 (by simp)

/-- Every actual spanning tree has exactly one missing edge, proved using
the finite edge count difference rather than assuming the cycle picture. Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclic_spanningTree_missing [Fintype V] (G : UnicyclicGraph V) (T : UnicyclicSpanningTree G) :
    ∃ e : (cycleEdgesGraph G.val).edgeSet, G.val.deleteEdges {e.val}=T.val.val := by
  classical
  have hG : G.val.edgeFinset.card=Fintype.card V := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    exact G.prop.2
  have hT : T.val.val.edgeFinset.card+1=Fintype.card V := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    exact (isTree_iff_connected_and_card.mp T.val.prop).2
  have hsub : T.val.val.edgeFinset⊆G.val.edgeFinset := edgeFinset_mono T.prop
  have hc : (G.val.edgeFinset\T.val.val.edgeFinset).card=1 := by
    rw [card_sdiff_of_subset hsub,hG]
    omega
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have he₀ : e∈G.val.edgeFinset\T.val.val.edgeFinset := by rw [he]; simp
  have heG : e∈G.val.edgeSet := mem_edgeFinset.mp (mem_sdiff.mp he₀).1
  have hdiff : G.val.edgeSet\T.val.val.edgeSet={e} := by
    ext f
    have hh := congrArg (fun S : Finset (Sym2 V) => f∈S) he
    simpa only [Set.mem_diff,Set.mem_singleton_iff,Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,Finset.mem_singleton] using Iff.of_eq hh
  have hdel : G.val.deleteEdges {e}=T.val.val := by
    rw [←hdiff,deleteEdges_sdiff_eq_of_le T.prop]
  have hconn : (G.val.deleteEdges {e}).Connected := by rw [hdel]; exact T.val.prop.connected
  exact ⟨⟨e,unicyclic_missingEdge_onCycle G e heG hconn⟩,hdel⟩

/-- Bijection between real, unordered cycle edges and real spanning trees. Math Workspace anchor: h-c8d862011a089921 -/
def unicyclicSpanningTreeEquiv [Fintype V] (G : UnicyclicGraph V) :
    (cycleEdgesGraph G.val).edgeSet ≃ UnicyclicSpanningTree G :=
  Equiv.ofBijective (unicyclicDeleteAsSpanningTree G) ⟨unicyclicDeleteAsSpanningTree_injective G,by
    intro T
    obtain ⟨e,he⟩ := unicyclic_spanningTree_missing G T
    exact ⟨e,Subtype.ext (Subtype.ext he)⟩⟩

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicSpanningTree_count [Fintype V] (G : UnicyclicGraph V) :
    Nat.card (UnicyclicSpanningTree G)=cycleLength G.val :=
  (Nat.card_congr (unicyclicSpanningTreeEquiv G)).symm

/-- Literal representations of G as a tree plus one missing non-loop
undirected edge. No orientation or multiplicity is hidden. Math Workspace anchor: h-c8d862011a089921 -/
def UnicyclicTreePlusEdge (G : UnicyclicGraph V) :=
  {p : LabelledTree V × Sym2 V //
    p.2∉p.1.val.edgeSet ∧ ¬p.2.IsDiag ∧ p.1.val⊔fromEdgeSet {p.2}=G.val}

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicSingletonEdgeSet (G : SimpleGraph V) (e : Sym2 V) (he : e∈G.edgeSet) :
    (fromEdgeSet ({e}:Set (Sym2 V))).edgeSet={e} := by
  rw [edgeSet_fromEdgeSet]
  ext f
  simp only [Set.mem_diff,Set.mem_singleton_iff,Sym2.mem_diagSet]
  constructor
  · exact And.left
  · intro h
    subst f
    exact ⟨rfl,G.not_isDiag_of_mem_edgeSet he⟩

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclic_delete_add_back (G : UnicyclicGraph V) (e : (cycleEdgesGraph G.val).edgeSet) :
    G.val.deleteEdges {e.val}⊔fromEdgeSet {e.val}=G.val := by
  have he := ((cycleEdgesGraph_mem_iff G.val e.val).1 e.prop).1
  apply edgeSet_inj.mp
  rw [edgeSet_sup,edgeSet_deleteEdges,unicyclicSingletonEdgeSet G.val e.val he]
  ext f
  simp only [Set.mem_union,Set.mem_diff,Set.mem_singleton_iff]
  by_cases h : f=e.val
  · subst f
    simp [he]
  · simp [h]

/-- Math Workspace anchor: h-c8d862011a089921 -/
def unicyclicDeleteAsTreePlusEdge [Fintype V] (G : UnicyclicGraph V)
    (e : (cycleEdgesGraph G.val).edgeSet) : UnicyclicTreePlusEdge G := by
  have he := ((cycleEdgesGraph_mem_iff G.val e.val).1 e.prop).1
  refine ⟨((unicyclicDeleteAsSpanningTree G e).val,e.val),?_,G.val.not_isDiag_of_mem_edgeSet he,
    unicyclic_delete_add_back G e⟩
  change e.val∉(G.val.deleteEdges {e.val}).edgeSet
  rw [edgeSet_deleteEdges]
  simp

/-- True fibre of the tree-plus-edge construction, one representation per
unoriented actual cycle edge. Math Workspace anchor: h-c8d862011a089921 -/
def unicyclicTreePlusEdgeEquiv [Fintype V] (G : UnicyclicGraph V) :
    (cycleEdgesGraph G.val).edgeSet ≃ UnicyclicTreePlusEdge G := by
  apply Equiv.ofBijective (unicyclicDeleteAsTreePlusEdge G)
  constructor
  · intro e f h
    apply Subtype.ext
    exact congrArg (fun p : UnicyclicTreePlusEdge G => p.val.2) h
  · intro p
    rcases p with ⟨⟨T,e⟩,hnon,hdiag,hadd⟩
    have he : e∈G.val.edgeSet := by
      rw [←hadd,edgeSet_sup,Set.mem_union,edgeSet_fromEdgeSet]
      exact Or.inr ⟨by simp,by simpa only [Sym2.mem_diagSet] using hdiag⟩
    have hdel : G.val.deleteEdges {e}=T.val := by
      apply edgeSet_inj.mp
      rw [←hadd,edgeSet_deleteEdges,edgeSet_sup,unicyclicSingletonEdgeSet G.val e he]
      ext f
      simp only [Set.mem_diff,Set.mem_union,Set.mem_singleton_iff]
      by_cases hf : f=e
      · subst f
        simp [hnon]
      · simp [hf]
    have hconn : (G.val.deleteEdges {e}).Connected := by rw [hdel]; exact T.prop.connected
    let e' : (cycleEdgesGraph G.val).edgeSet := ⟨e,unicyclic_missingEdge_onCycle G e he hconn⟩
    refine ⟨e',Subtype.ext ?_⟩
    exact Prod.ext (Subtype.ext hdel) rfl

/-- Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreePlusEdge_count [Fintype V] (G : UnicyclicGraph V) :
    Nat.card (UnicyclicTreePlusEdge G)=cycleLength G.val :=
  (Nat.card_congr (unicyclicTreePlusEdgeEquiv G)).symm

/-- Already at n=4 the actual fibres differ, so a fixed overcount divisor
cannot recover the number of graphs from all tree-plus-edge pairs. Math Workspace anchor: h-c8d862011a089921 -/
theorem unicyclicTreePlusEdge_nonconstant_four :
    ∃ G H : UnicyclicGraph (Fin 4),
      Nat.card (UnicyclicTreePlusEdge G)=3 ∧ Nat.card (UnicyclicTreePlusEdge H)=4 := by
  have h₃ : 0<Nat.card (UnicyclicGraphLength (Fin 4) 3) := by
    change 0<unicyclicCount 4 3
    rw [unicyclicFour_triangle_formula]
    norm_num
  have h₄ : 0<Nat.card (UnicyclicGraphLength (Fin 4) 4) := by
    change 0<unicyclicCount 4 4
    rw [unicyclicFour_square_formula]
    norm_num
  obtain ⟨G⟩ := (Nat.card_pos_iff.mp h₃).1
  obtain ⟨H⟩ := (Nat.card_pos_iff.mp h₄).1
  exact ⟨G.val,H.val,(unicyclicTreePlusEdge_count G.val).trans G.prop,
    (unicyclicTreePlusEdge_count H.val).trans H.prop⟩

end
end MathLibrary.AnalyticCombinatorics
