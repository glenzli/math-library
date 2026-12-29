import MathLibrary.AnalyticCombinatorics.UnicyclicGammaMoments
import Mathlib.Data.Sym.Card

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- An actual finite undirected multigraph on labelled vertices: one
multiplicity for each unordered endpoint pair, including loops. Math Workspace anchor: h-e73b494434f1b3c5 -/
def KernelMultiplicity (v : ℕ) := Sym2 (Fin v)→ℕ

/-- Actual separate edge tokens, so parallel edges contribute separately. Math Workspace anchor: h-e73b494434f1b3c5 -/
def KernelEdgeToken {v : ℕ} (m : KernelMultiplicity v) :=
  Σ e : Sym2 (Fin v), Fin (m e)

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelEdgeCount {v : ℕ} (m : KernelMultiplicity v) : ℕ := ∑ e,m e

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelEdgeCount_actual {v : ℕ} (m : KernelMultiplicity v) :
    Nat.card (KernelEdgeToken m)=kernelEdgeCount m := by
  unfold KernelEdgeToken kernelEdgeCount
  rw [Nat.card_sigma]
  simp

/-- Counting occurrences in the two-entry endpoint multiset counts each
ordinary edge once at each endpoint and each loop twice. Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelVertexDegree {v : ℕ} (m : KernelMultiplicity v) (a : Fin v) : ℕ :=
  ∑ e,m e*e.toMultiset.count a

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelUnderlyingGraph {v : ℕ} (m : KernelMultiplicity v) : SimpleGraph (Fin v) where
  Adj a b := a≠b ∧ 0<m s(a,b)
  symm a b h := ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

/-- Exactly the hypotheses on the multigraph kernel produced in 18.1. Math Workspace anchor: h-e73b494434f1b3c5 -/
def IsBicyclicKernel {v : ℕ} (m : KernelMultiplicity v) : Prop :=
  (kernelUnderlyingGraph m).Connected ∧ kernelEdgeCount m=v+1 ∧
    ∀ a,3≤kernelVertexDegree m a

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelHandshake {v : ℕ} (m : KernelMultiplicity v) :
    (∑ a,kernelVertexDegree m a)=2*kernelEdgeCount m := by
  unfold kernelVertexDegree kernelEdgeCount
  rw [sum_comm]
  simp_rw [←mul_sum,Multiset.sum_count_eq_card (fun _ _ => mem_univ _),Sym2.card_toMultiset]
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => Nat.mul_comm _ _)

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem bicyclicKernel_vertices {v : ℕ} (m : KernelMultiplicity v) (h : IsBicyclicKernel m) :
    v=1 ∨ v=2 := by
  have hnon : 0<v := by
    have hne : Nonempty (Fin v) := h.1.nonempty
    simpa using (Fintype.card_pos_iff.mpr hne)
  have hd : (∑ _a : Fin v,3)≤∑ a,kernelVertexDegree m a :=
    sum_le_sum fun a _ => h.2.2 a
  rw [kernelHandshake,h.2.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  change v*3≤2*(v+1) at hd
  omega

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelSym2One_univ :
    (univ : Finset (Sym2 (Fin 1)))={s(0,0)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    fin_cases a
    fin_cases b
    constructor
    · intro _
      exact mem_singleton.mpr rfl
    · intro _
      exact mem_univ _ 

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelSym2Two_univ :
    (univ : Finset (Sym2 (Fin 2)))={s(0,0),s(0,1),s(1,1)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b => fin_cases a <;> fin_cases b <;> simp

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelOne_count (m : KernelMultiplicity 1) :
    kernelEdgeCount m=m s(0,0) := by
  unfold kernelEdgeCount
  rw [kernelSym2One_univ,sum_singleton]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelTwo_count (m : KernelMultiplicity 2) :
    kernelEdgeCount m=m s(0,0)+m s(0,1)+m s(1,1) := by
  unfold kernelEdgeCount
  rw [kernelSym2Two_univ,sum_insert (by simp),
    sum_insert (by simp),sum_singleton]
  omega

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelOne_degree (m : KernelMultiplicity 1) :
    kernelVertexDegree m 0=2*m s(0,0) := by
  unfold kernelVertexDegree
  rw [kernelSym2One_univ,sum_singleton]
  simp [Sym2.toMultiset,Nat.mul_comm]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelTwo_degree_zero (m : KernelMultiplicity 2) :
    kernelVertexDegree m 0=2*m s(0,0)+m s(0,1) := by
  unfold kernelVertexDegree
  rw [kernelSym2Two_univ,sum_insert (by simp),
    sum_insert (by simp),sum_singleton]
  simp [Sym2.toMultiset,Nat.mul_comm]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelTwo_degree_one (m : KernelMultiplicity 2) :
    kernelVertexDegree m 1=2*m s(1,1)+m s(0,1) := by
  unfold kernelVertexDegree
  rw [kernelSym2Two_univ,sum_insert (by simp),
    sum_insert (by simp),sum_singleton]
  simp [Sym2.toMultiset,Nat.mul_comm,Nat.add_comm]

/-- The exact three candidate multigraphs, with literal loop and cross-edge
multiplicities, rather than names of abstract graph shapes alone. Math Workspace anchor: h-e73b494434f1b3c5 -/
def figureEightKernel : KernelMultiplicity 1 := fun _=>2

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def thetaKernel : KernelMultiplicity 2 := fun e=>if e.IsDiag then 0 else 3

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def dumbbellKernel : KernelMultiplicity 2 := fun _=>1

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem bicyclicKernel_one_classification (m : KernelMultiplicity 1) (h : IsBicyclicKernel m) :
    m=figureEightKernel := by
  have he := h.2.1
  rw [kernelOne_count] at he
  funext e
  induction e using Sym2.inductionOn with
  | _ a b => fin_cases a; fin_cases b; exact he

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem bicyclicKernel_two_cross_positive (m : KernelMultiplicity 2)
    (hconn : (kernelUnderlyingGraph m).Connected) : 0<m s(0,1) := by
  obtain ⟨a,ha⟩ := hconn.preconnected.exists_adj_of_nontrivial (0:Fin 2)
  fin_cases a
  · exact False.elim (ha.1 rfl)
  · exact ha.2

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem bicyclicKernel_two_classification (m : KernelMultiplicity 2) (h : IsBicyclicKernel m) :
    m=thetaKernel ∨ m=dumbbellKernel := by
  have he := h.2.1
  rw [kernelTwo_count] at he
  have hd0 := h.2.2 (0:Fin 2)
  have hd1 := h.2.2 (1:Fin 2)
  rw [kernelTwo_degree_zero] at hd0
  rw [kernelTwo_degree_one] at hd1
  have hb := bicyclicKernel_two_cross_positive m h.1
  have hcases : (m s(0,0)=0 ∧ m s(0,1)=3 ∧ m s(1,1)=0) ∨
      (m s(0,0)=1 ∧ m s(0,1)=1 ∧ m s(1,1)=1) := by omega
  rcases hcases with hth|hdb
  · left
    funext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      fin_cases a <;> fin_cases b <;>
        simp [thetaKernel,Sym2.mk_isDiag_iff,Sym2.eq_swap (a:=(1:Fin 2)) (b:=0),hth.1,hth.2.1,hth.2.2]
  · right
    funext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      fin_cases a <;> fin_cases b <;>
        simp [dumbbellKernel,Sym2.eq_swap (a:=(1:Fin 2)) (b:=0),hdb.1,hdb.2.1,hdb.2.2]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem figureEightKernel_isBicyclic : IsBicyclicKernel figureEightKernel := by
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨0,fun w=>?_⟩,?_ ,?_⟩
  · fin_cases w
    exact Reachable.refl _
  · rw [kernelOne_count]
    rfl
  · intro a
    fin_cases a
    change 3≤kernelVertexDegree figureEightKernel 0
    rw [kernelOne_degree]
    norm_num [figureEightKernel]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem thetaKernel_isBicyclic : IsBicyclicKernel thetaKernel := by
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨0,fun w=>?_⟩,?_ ,?_⟩
  · fin_cases w
    · exact Reachable.refl _
    · apply Adj.reachable
      simp [kernelUnderlyingGraph,thetaKernel,Sym2.mk_isDiag_iff]
  · rw [kernelTwo_count]
    norm_num [thetaKernel,Sym2.mk_isDiag_iff]
  · intro a
    fin_cases a
    · change 3≤kernelVertexDegree thetaKernel 0
      rw [kernelTwo_degree_zero]
      norm_num [thetaKernel,Sym2.mk_isDiag_iff]
    · change 3≤kernelVertexDegree thetaKernel 1
      rw [kernelTwo_degree_one]
      norm_num [thetaKernel,Sym2.mk_isDiag_iff]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem dumbbellKernel_isBicyclic : IsBicyclicKernel dumbbellKernel := by
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨0,fun w=>?_⟩,?_ ,?_⟩
  · fin_cases w
    · exact Reachable.refl _
    · apply Adj.reachable
      simp [kernelUnderlyingGraph,dumbbellKernel]
  · rw [kernelTwo_count]
    rfl
  · intro a
    fin_cases a
    · change 3≤kernelVertexDegree dumbbellKernel 0
      rw [kernelTwo_degree_zero]
      norm_num [dumbbellKernel]
    · change 3≤kernelVertexDegree dumbbellKernel 1
      rw [kernelTwo_degree_one]
      norm_num [dumbbellKernel]

/-- A path representing one multigraph edge. The interior labels are
ordinary graph vertices, distinct globally from all hub labels. Math Workspace anchor: h-e73b494434f1b3c5 -/
structure KernelPathSegment (v n : ℕ) where
  start : Fin v
  finish : Fin v
  interior : List (Fin n)
  deriving DecidableEq

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelPathVertices {v n : ℕ} (hub : Fin v→Fin n) (p : KernelPathSegment v n) :
    List (Fin n) := hub p.start::(p.interior++[hub p.finish])

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelConsecutiveEdges {n : ℕ} : List (Fin n)→List (Sym2 (Fin n))
  | a::b::rest => s(a,b)::kernelConsecutiveEdges (b::rest)
  | _ => []

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelExpandedEdges {v n : ℕ} (hub : Fin v→Fin n) (ps : List (KernelPathSegment v n)) :
    List (Sym2 (Fin n)) := ps.flatMap (fun p=>kernelConsecutiveEdges (kernelPathVertices hub p))

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def kernelExpandedGraph {v n : ℕ} (hub : Fin v→Fin n) (ps : List (KernelPathSegment v n)) :
    SimpleGraph (Fin n) := fromEdgeSet (↑(kernelExpandedEdges hub ps).toFinset : Set (Sym2 (Fin n)))

/-- A fully concrete subdivision certificate. Its actual graph edges are
precisely all consecutive pairs of the segments. Disjoint interiors,
loop length, edge simplicity, exact endpoint multiplicities, and the
actual two-core degrees and connectedness are separate checked conditions. Math Workspace anchor: h-e73b494434f1b3c5 -/
structure KernelSubdivisionCertificate {v n : ℕ} (m : KernelMultiplicity v)
    (hub : Fin v→Fin n) (ps : List (KernelPathSegment v n)) : Prop where
  hubInjective : Function.Injective hub
  interiorsDistinct : (ps.flatMap KernelPathSegment.interior).Nodup
  interiorsOffHub : ∀ a : Fin v, hub a∉ps.flatMap KernelPathSegment.interior
  allLabels : ∀ x : Fin n, (∃ a,hub a=x) ∨ x∈ps.flatMap KernelPathSegment.interior
  loopLength : ∀ p∈ps,p.start=p.finish→2≤p.interior.length
  simpleEdges : (kernelExpandedEdges hub ps).Nodup
  noLoops : ∀ e∈kernelExpandedEdges hub ps,¬e.IsDiag
  endpoints : ∀ e, (ps.map (fun p=>s(p.start,p.finish))).count e=m e
  actualConnected : (kernelExpandedGraph hub ps).Connected
  actualSurplus : Nat.card (kernelExpandedGraph hub ps).edgeSet=n+1
  actualHubDegrees : ∀ a, (kernelExpandedGraph hub ps).degree (hub a)=kernelVertexDegree m a
  actualInteriorDegrees : ∀ x∈ps.flatMap KernelPathSegment.interior,
      (kernelExpandedGraph hub ps).degree x=2

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem kernelExpandedGraph_edgeFinset {v n : ℕ} (hub : Fin v→Fin n)
    (ps : List (KernelPathSegment v n)) (h : ∀ e∈kernelExpandedEdges hub ps,¬e.IsDiag) :
    (kernelExpandedGraph hub ps).edgeFinset=(kernelExpandedEdges hub ps).toFinset := by
  ext e
  rw [mem_edgeFinset,kernelExpandedGraph,edgeSet_fromEdgeSet]
  simp only [Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet,List.mem_toFinset]
  exact ⟨And.left,fun he=>⟨he,h e he⟩⟩

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def figureEightHub (_a : Fin 1) : Fin 5 := 0
/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def figureEightSegments : List (KernelPathSegment 1 5) :=
  [⟨0,0,[1,2]⟩,⟨0,0,[3,4]⟩]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def thetaHub (a : Fin 2) : Fin 4 := a.castLE (by norm_num)
/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def thetaSegments : List (KernelPathSegment 2 4) :=
  [⟨0,1,[]⟩,⟨0,1,[2]⟩,⟨0,1,[3]⟩]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def dumbbellHub (a : Fin 2) : Fin 6 := a.castLE (by norm_num)
/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
def dumbbellSegments : List (KernelPathSegment 2 6) :=
  [⟨0,0,[2,3]⟩,⟨1,1,[4,5]⟩,⟨0,1,[]⟩]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem figureEight_actual_edges :
    kernelExpandedEdges figureEightHub figureEightSegments=
      [s(0,1),s(1,2),s(2,0),s(0,3),s(3,4),s(4,0)] := rfl

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem theta_actual_edges :
    kernelExpandedEdges thetaHub thetaSegments=
      [s(0,1),s(0,2),s(2,1),s(0,3),s(3,1)] := rfl

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem dumbbell_actual_edges :
    kernelExpandedEdges dumbbellHub dumbbellSegments=
      [s(0,2),s(2,3),s(3,0),s(1,4),s(4,5),s(5,1),s(0,1)] := rfl

/-- All explicit degree checks reduce the actual graph neighbour set to
its finite list rather than assuming the compressed graph degree. Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem figureEightActualNeighbors (a : Fin 5) :
    (kernelExpandedGraph figureEightHub figureEightSegments).neighborFinset a=
      (if a=0 then {1,2,3,4} else if a=1 then {0,2} else if a=2 then {0,1}
        else if a=3 then {0,4} else {0,3}) := by
  ext b
  rw [mem_neighborFinset,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;>
    simp [figureEight_actual_edges,fromEdgeSet_adj]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem thetaActualNeighbors (a : Fin 4) :
    (kernelExpandedGraph thetaHub thetaSegments).neighborFinset a=
      (if a=0 then {1,2,3} else if a=1 then {0,2,3} else {0,1}) := by
  ext b
  rw [mem_neighborFinset,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;>
    simp [theta_actual_edges,fromEdgeSet_adj]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem dumbbellActualNeighbors (a : Fin 6) :
    (kernelExpandedGraph dumbbellHub dumbbellSegments).neighborFinset a=
      (if a=0 then {1,2,3} else if a=1 then {0,4,5} else if a=2 then {0,3}
        else if a=3 then {0,2} else if a=4 then {1,5} else {1,4}) := by
  ext b
  rw [mem_neighborFinset,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;>
    simp [dumbbell_actual_edges,fromEdgeSet_adj]

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem figureEight_realization :
    KernelSubdivisionCertificate figureEightKernel figureEightHub figureEightSegments := by
  constructor
  · intro a b _
    exact Subsingleton.elim a b
  · decide
  · intro a
    fin_cases a
    decide
  · intro x
    fin_cases x
    · exact Or.inl ⟨0,rfl⟩
    all_goals exact Or.inr (by decide)
  · intro p hp he
    simp [figureEightSegments] at hp
    rcases hp with h|h <;> subst p <;> decide
  · rw [figureEight_actual_edges]; decide
  · rw [figureEight_actual_edges]
    intro e he
    simp at he
    rcases he with h|h|h|h|h|h <;> subst e <;> decide
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a; fin_cases b; decide
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨0,fun x=>?_⟩
    fin_cases x
    · exact Reachable.refl _
    all_goals apply Adj.reachable; simp [kernelExpandedGraph,figureEight_actual_edges,fromEdgeSet_adj]
  · rw [Nat.card_eq_fintype_card,←edgeFinset_card,
      kernelExpandedGraph_edgeFinset _ _ (by rw [figureEight_actual_edges]; decide),
      figureEight_actual_edges]
    decide
  · intro a
    fin_cases a
    change (kernelExpandedGraph figureEightHub figureEightSegments).degree 0=kernelVertexDegree figureEightKernel 0
    rw [SimpleGraph.degree,figureEightActualNeighbors,kernelOne_degree]
    decide
  · intro x hx
    fin_cases x
    · simp [figureEightSegments] at hx
    all_goals rw [SimpleGraph.degree,figureEightActualNeighbors]; decide

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem theta_realization :
    KernelSubdivisionCertificate thetaKernel thetaHub thetaSegments := by
  constructor
  · intro a b h
    exact Fin.ext (congrArg (fun x : Fin 4 => x.val) h)
  · decide
  · intro a
    fin_cases a <;> decide
  · intro x
    fin_cases x
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    all_goals exact Or.inr (by decide)
  · intro p hp he
    simp [thetaSegments] at hp
    rcases hp with h|h|h <;> subst p <;> contradiction
  · rw [theta_actual_edges]; decide
  · rw [theta_actual_edges]; decide
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨0,fun x=>?_⟩
    fin_cases x
    · exact Reachable.refl _
    all_goals apply Adj.reachable; simp [kernelExpandedGraph,theta_actual_edges,fromEdgeSet_adj]
  · rw [Nat.card_eq_fintype_card,←edgeFinset_card,
      kernelExpandedGraph_edgeFinset _ _ (by rw [theta_actual_edges]; decide),theta_actual_edges]
    decide
  · intro a
    fin_cases a
    · change (kernelExpandedGraph thetaHub thetaSegments).degree 0=kernelVertexDegree thetaKernel 0
      rw [SimpleGraph.degree,thetaActualNeighbors,kernelTwo_degree_zero]
      decide
    · change (kernelExpandedGraph thetaHub thetaSegments).degree 1=kernelVertexDegree thetaKernel 1
      rw [SimpleGraph.degree,thetaActualNeighbors,kernelTwo_degree_one]
      decide
  · intro x hx
    fin_cases x
    · simp [thetaSegments] at hx
    · simp [thetaSegments] at hx
    all_goals rw [SimpleGraph.degree,thetaActualNeighbors]; decide

/-- Math Workspace anchor: h-e73b494434f1b3c5 -/
theorem dumbbell_realization :
    KernelSubdivisionCertificate dumbbellKernel dumbbellHub dumbbellSegments := by
  constructor
  · intro a b h
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) h)
  · decide
  · intro a
    fin_cases a <;> decide
  · intro x
    fin_cases x
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    all_goals exact Or.inr (by decide)
  · intro p hp he
    simp [dumbbellSegments] at hp
    rcases hp with h|h|h <;> subst p
    · decide
    · decide
    · contradiction
  · rw [dumbbell_actual_edges]; decide
  · rw [dumbbell_actual_edges]; decide
  · intro e
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> decide
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨0,fun x=>?_⟩
    have h01 : (kernelExpandedGraph dumbbellHub dumbbellSegments).Adj 0 1 := by
      simp [kernelExpandedGraph,dumbbell_actual_edges,fromEdgeSet_adj]
    fin_cases x
    · exact Reachable.refl _
    · exact h01.reachable
    · apply Adj.reachable; simp [kernelExpandedGraph,dumbbell_actual_edges,fromEdgeSet_adj]
    · apply Adj.reachable; simp [kernelExpandedGraph,dumbbell_actual_edges,fromEdgeSet_adj]
    · exact h01.reachable.trans (Adj.reachable (by simp [kernelExpandedGraph,dumbbell_actual_edges,fromEdgeSet_adj]))
    · exact h01.reachable.trans (Adj.reachable (by simp [kernelExpandedGraph,dumbbell_actual_edges,fromEdgeSet_adj]))
  · rw [Nat.card_eq_fintype_card,←edgeFinset_card,
      kernelExpandedGraph_edgeFinset _ _ (by rw [dumbbell_actual_edges]; decide),dumbbell_actual_edges]
    decide
  · intro a
    fin_cases a
    · change (kernelExpandedGraph dumbbellHub dumbbellSegments).degree 0=kernelVertexDegree dumbbellKernel 0
      rw [SimpleGraph.degree,dumbbellActualNeighbors,kernelTwo_degree_zero]
      decide
    · change (kernelExpandedGraph dumbbellHub dumbbellSegments).degree 1=kernelVertexDegree dumbbellKernel 1
      rw [SimpleGraph.degree,dumbbellActualNeighbors,kernelTwo_degree_one]
      decide
  · intro x hx
    fin_cases x
    · simp [dumbbellSegments] at hx
    · simp [dumbbellSegments] at hx
    all_goals rw [SimpleGraph.degree,dumbbellActualNeighbors]; decide

end
end MathLibrary.AnalyticCombinatorics
