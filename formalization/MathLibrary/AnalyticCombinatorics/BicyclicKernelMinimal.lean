import MathLibrary.AnalyticCombinatorics.BicyclicKernelClassification

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Counting the actual disjoint hub and interior label sets. Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem kernelSubdivision_vertexCount {v n : ℕ} {m : KernelMultiplicity v}
    {hub : Fin v→Fin n} {ps : List (KernelPathSegment v n)}
    (h : KernelSubdivisionCertificate m hub ps) :
    n=v+(ps.flatMap KernelPathSegment.interior).length := by
  let A := (univ : Finset (Fin v)).image hub
  let I := (ps.flatMap KernelPathSegment.interior).toFinset
  have ha : A.card=v := by
    dsimp [A]
    rw [card_image_of_injective _ h.hubInjective,card_univ,Fintype.card_fin]
  have hi : I.card=(ps.flatMap KernelPathSegment.interior).length :=
    List.toFinset_card_of_nodup h.interiorsDistinct
  have hd : Disjoint A I := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    obtain ⟨a,-,rfl⟩ := mem_image.mp hx
    exact h.interiorsOffHub a (List.mem_toFinset.mp hxi)
  have hu : A∪I=univ := by
    ext x
    simp only [mem_union,mem_univ,iff_true]
    rcases h.allLabels x with ⟨a,ha⟩|hi
    · exact Or.inl (mem_image.mpr ⟨a,mem_univ _,ha⟩)
    · exact Or.inr (List.mem_toFinset.mpr hi)
  have hc := card_union_of_disjoint hd
  rw [hu,card_univ,Fintype.card_fin,ha,hi] at hc
  exact hc

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem kernelSubdivision_segments_count {v n : ℕ} {m : KernelMultiplicity v}
    {hub : Fin v→Fin n} {ps : List (KernelPathSegment v n)}
    (h : KernelSubdivisionCertificate m hub ps) :
    ps.length=kernelEdgeCount m := by
  let l := ps.map (fun p=>s(p.start,p.finish))
  have he : (∑ e : Sym2 (Fin v),l.count e)=l.length := by
    have hh := Multiset.sum_count_eq_card (s:=(univ : Finset (Sym2 (Fin v))))
      (m:=(l:Multiset (Sym2 (Fin v)))) (fun _ _ => mem_univ _)
    simpa using hh
  have hl : l.length=ps.length := List.length_map _
  rw [hl] at he
  unfold kernelEdgeCount
  have hm : (∑ e : Sym2 (Fin v),l.count e)=∑ e,m e :=
    sum_congr rfl (fun e _=>h.endpoints e)
  exact he.symm.trans hm

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem figureEight_minimal_vertices {n : ℕ} {hub : Fin 1→Fin n}
    {ps : List (KernelPathSegment 1 n)}
    (h : KernelSubdivisionCertificate figureEightKernel hub ps) : 5≤n := by
  have hn := kernelSubdivision_vertexCount h
  have hlen := kernelSubdivision_segments_count h
  rw [kernelOne_count] at hlen
  change ps.length=2 at hlen
  obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hlen
  have hp := h.loopLength p (by simp) (Subsingleton.elim _ _)
  have hq := h.loopLength q (by simp) (Subsingleton.elim _ _)
  simp at hn
  omega

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem theta_segment_not_loop {n : ℕ} {hub : Fin 2→Fin n}
    {ps : List (KernelPathSegment 2 n)}
    (h : KernelSubdivisionCertificate thetaKernel hub ps)
    (p : KernelPathSegment 2 n) (hp : p∈ps) :
    p.start≠p.finish := by
  intro he
  have hm := h.endpoints s(p.start,p.finish)
  have hc : 0<(ps.map (fun p=>s(p.start,p.finish))).count s(p.start,p.finish) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hzero : thetaKernel s(p.start,p.finish)=0 := by
    simp [thetaKernel,Sym2.mk_isDiag_iff,he]
  rw [hzero] at hm
  omega

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem theta_empty_segment_edge {n : ℕ} (hub : Fin 2→Fin n)
    (p : KernelPathSegment 2 n) (hne : p.start≠p.finish) (he : p.interior=[]) :
    kernelConsecutiveEdges (kernelPathVertices hub p)=[s(hub 0,hub 1)] := by
  rcases p with ⟨a,b,interior⟩
  change a≠b at hne
  change interior=[] at he
  subst interior
  fin_cases a <;> fin_cases b <;> simp_all [kernelPathVertices,kernelConsecutiveEdges,Sym2.eq_swap]

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem theta_segment_length_or_direct_count {n : ℕ} (hub : Fin 2→Fin n)
    (p : KernelPathSegment 2 n) (hne : p.start≠p.finish) :
    1≤p.interior.length+
      (kernelConsecutiveEdges (kernelPathVertices hub p)).count s(hub 0,hub 1) := by
  by_cases hp : p.interior=[]
  · rw [theta_empty_segment_edge hub p hne hp,hp]
    simp
  · have hn : 0<p.interior.length := List.length_pos_iff.mpr hp
    omega

/-- At most one direct path, because the true expanded edge list has no
repeated unordered edge; this forces two nonempty interiors. Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem theta_minimal_vertices {n : ℕ} {hub : Fin 2→Fin n}
    {ps : List (KernelPathSegment 2 n)}
    (h : KernelSubdivisionCertificate thetaKernel hub ps) : 4≤n := by
  have hn := kernelSubdivision_vertexCount h
  have hlen := kernelSubdivision_segments_count h
  rw [kernelTwo_count] at hlen
  simp [thetaKernel,Sym2.mk_isDiag_iff] at hlen
  obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp hlen
  let e := s(hub 0,hub 1)
  let c := fun p : KernelPathSegment 2 n =>
    (kernelConsecutiveEdges (kernelPathVertices hub p)).count e
  have hp := theta_segment_length_or_direct_count hub p (theta_segment_not_loop h p (by simp))
  have hq := theta_segment_length_or_direct_count hub q (theta_segment_not_loop h q (by simp))
  have hr := theta_segment_length_or_direct_count hub r (theta_segment_not_loop h r (by simp))
  change 1≤p.interior.length+c p at hp
  change 1≤q.interior.length+c q at hq
  change 1≤r.interior.length+c r at hr
  have hc := List.nodup_iff_count_le_one.mp h.simpleEdges e
  simp only [kernelExpandedEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append] at hc
  change c p+(c q+c r)≤1 at hc
  simp at hn
  omega

/-- At equality the three true paths have lengths 1,2,2, in some order. Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem theta_minimal_three_path_lengths {hub : Fin 2→Fin 4}
    {ps : List (KernelPathSegment 2 4)} (h : KernelSubdivisionCertificate thetaKernel hub ps) :
    (ps.map (fun p=>p.interior.length+1)).Perm [1,2,2] := by
  have hn := kernelSubdivision_vertexCount h
  have hlen := kernelSubdivision_segments_count h
  rw [kernelTwo_count] at hlen
  simp [thetaKernel,Sym2.mk_isDiag_iff] at hlen
  obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp hlen
  let e := s(hub 0,hub 1)
  let c := fun p : KernelPathSegment 2 4 =>
    (kernelConsecutiveEdges (kernelPathVertices hub p)).count e
  have hp := theta_segment_length_or_direct_count hub p (theta_segment_not_loop h p (by simp))
  have hq := theta_segment_length_or_direct_count hub q (theta_segment_not_loop h q (by simp))
  have hr := theta_segment_length_or_direct_count hub r (theta_segment_not_loop h r (by simp))
  change 1≤p.interior.length+c p at hp
  change 1≤q.interior.length+c q at hq
  change 1≤r.interior.length+c r at hr
  have hc := List.nodup_iff_count_le_one.mp h.simpleEdges e
  simp only [kernelExpandedEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append] at hc
  change c p+(c q+c r)≤1 at hc
  simp at hn
  have hcases : (p.interior.length=0 ∧ q.interior.length=1 ∧ r.interior.length=1) ∨
    (p.interior.length=1 ∧ q.interior.length=0 ∧ r.interior.length=1) ∨
    (p.interior.length=1 ∧ q.interior.length=1 ∧ r.interior.length=0) := by omega
  rcases hcases with h₁|h₂|h₃
  · simp [h₁.1,h₁.2.1,h₁.2.2]
  · simp only [List.map_cons,List.map_nil,h₂.1,h₂.2.1,h₂.2.2]
    exact List.Perm.swap 1 2 [2]
  · simp only [List.map_cons,List.map_nil,h₃.1,h₃.2.1,h₃.2.2]
    exact (List.Perm.cons 2 (List.Perm.swap 1 2 [])).trans (List.Perm.swap 1 2 [2])

/-- Every loop at either end consumes at least two distinct interior
vertices. Summing the actual endpoint-pair counts counts the two loops. Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem dumbbell_loop_interior_bound {n : ℕ} (ps : List (KernelPathSegment 2 n))
    (hl : ∀ p∈ps,p.start=p.finish→2≤p.interior.length) :
    2*((ps.map (fun p=>s(p.start,p.finish))).count s(0,0)+
      (ps.map (fun p=>s(p.start,p.finish))).count s(1,1))≤
      (ps.flatMap KernelPathSegment.interior).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ht := ih (fun q hq=>hl q (by simp [hq]))
    rw [List.length_flatMap] at ht
    rcases p with ⟨a,b,l⟩
    have hp : a=b→2≤l.length := hl ⟨a,b,l⟩ (by simp)
    fin_cases a <;> fin_cases b <;>
      simp [List.flatMap_cons,List.length_append,Sym2.eq_swap] at hp ⊢
    all_goals omega

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem dumbbell_minimal_vertices {n : ℕ} {hub : Fin 2→Fin n}
    {ps : List (KernelPathSegment 2 n)}
    (h : KernelSubdivisionCertificate dumbbellKernel hub ps) : 6≤n := by
  have hn := kernelSubdivision_vertexCount h
  have hb := dumbbell_loop_interior_bound ps h.loopLength
  rw [h.endpoints s(0,0),h.endpoints s(1,1)] at hb
  change 2*(1+1)≤_ at hb
  omega

/-- True four-label simple graphs with five edges, not an abstract count. Math Workspace anchor: h-ec345fe1942ea2a8 -/
def FourFiveEdgeGraph := {G : SimpleGraph (Fin 4) // Nat.card G.edgeSet=5}

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem completeFour_edge_count : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet=6 := by
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  decide

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem completeFour_delete_edge_count (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    Nat.card ((⊤ : SimpleGraph (Fin 4)).deleteEdges {e.val}).edgeSet=5 := by
  have he := e.prop
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : Nat.card ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a,b)}).edgeSet+1=6 :=
      (delete_adj_card (⊤ : SimpleGraph (Fin 4)) (show (⊤ : SimpleGraph (Fin 4)).Adj a b from he)).trans completeFour_edge_count
    change Nat.card ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a,b)}).edgeSet=5
    exact Nat.add_right_cancel h

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
def fourFiveEdgeGraph_delete (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    FourFiveEdgeGraph := ⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {e.val},completeFour_delete_edge_count e⟩

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem fourFiveEdgeGraph_missing (G : FourFiveEdgeGraph) :
    ∃ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, (⊤ : SimpleGraph (Fin 4)).deleteEdges {e.val}=G.val := by
  classical
  have htop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card=6 := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,completeFour_edge_count]
  have hg : G.val.edgeFinset.card=5 := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,G.prop]
  have hc : ((⊤ : SimpleGraph (Fin 4)).edgeFinset\G.val.edgeFinset).card=1 := by
    rw [card_sdiff_of_subset (edgeFinset_mono le_top),htop,hg]
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have he₀ : e∈(⊤ : SimpleGraph (Fin 4)).edgeFinset\G.val.edgeFinset := by rw [he]; simp
  have hdiff : (⊤ : SimpleGraph (Fin 4)).edgeSet\G.val.edgeSet={e} := by
    ext f
    have hh := congrArg (fun S : Finset (Sym2 (Fin 4))=>f∈S) he
    simpa only [Set.mem_diff,Set.mem_singleton_iff,Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,Finset.mem_singleton] using Iff.of_eq hh
  refine ⟨⟨e,mem_edgeFinset.mp (mem_sdiff.mp he₀).1⟩,?_⟩
  rw [←hdiff,deleteEdges_sdiff_eq_of_le le_top]

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
def fourFiveEdgeGraph_equiv :
    (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ FourFiveEdgeGraph :=
  Equiv.ofBijective fourFiveEdgeGraph_delete ⟨by
    intro e f h
    apply Subtype.ext
    have hg : (⊤ : SimpleGraph (Fin 4)).deleteEdges {e.val}=
        (⊤ : SimpleGraph (Fin 4)).deleteEdges {f.val} := congrArg Subtype.val h
    by_contra hn
    have hmem : f.val∈((⊤ : SimpleGraph (Fin 4)).deleteEdges {e.val}).edgeSet := by
      rw [edgeSet_deleteEdges]
      exact ⟨f.prop,by simpa using Ne.symm hn⟩
    rw [hg,edgeSet_deleteEdges] at hmem
    exact hmem.2 (by simp),by
    intro G
    obtain ⟨e,he⟩ := fourFiveEdgeGraph_missing G
    exact ⟨e,Subtype.ext he⟩⟩

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem fourFiveEdgeGraph_count : Nat.card FourFiveEdgeGraph=6 := by
  rw [←Nat.card_congr fourFiveEdgeGraph_equiv,completeFour_edge_count]

/-- Real template is exactly K4 minus the edge between its interior labels. Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem thetaGraph_eq_complete_delete :
    kernelExpandedGraph thetaHub thetaSegments=(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2,3)} := by
  ext a b
  rw [deleteEdges_adj,kernelExpandedGraph]
  fin_cases a <;> fin_cases b <;> simp [theta_actual_edges,fromEdgeSet_adj,top_adj]

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem fourFiveEdgeGraph_theta_shape (G : FourFiveEdgeGraph) :
    Nonempty (G.val ≃g kernelExpandedGraph thetaHub thetaSegments) := by
  obtain ⟨⟨e,he⟩,hdel⟩ := fourFiveEdgeGraph_missing G
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a≠b := he
    obtain ⟨f,ha,hb⟩ := degreePair_relabel_exists hab (by decide : (2:Fin 4)≠3)
    refine ⟨⟨f,?_⟩⟩
    intro x y
    rw [←hdel,thetaGraph_eq_complete_delete,deleteEdges_adj,deleteEdges_adj]
    simp only [top_adj,Set.mem_singleton_iff,Sym2.eq_iff,←ha,←hb,f.injective.eq_iff]
    exact and_congr (not_congr f.injective.eq_iff) Iff.rfl

/-- Actual isomorphism class of minimal theta cores: graphs on four labels
which are relabelings of the verified simple theta path subdivision. Math Workspace anchor: h-ec345fe1942ea2a8 -/
def FourThetaCore := {G : SimpleGraph (Fin 4) //
  Nonempty (G ≃g kernelExpandedGraph thetaHub thetaSegments)}

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
def fourThetaCore_equiv : FourFiveEdgeGraph ≃ FourThetaCore := by
  refine ⟨fun G=>⟨G.val,fourFiveEdgeGraph_theta_shape G⟩,
    fun G=>⟨G.val,?_⟩,fun _=>rfl,fun _=>rfl⟩
  obtain ⟨f⟩ := G.prop
  exact (Nat.card_congr f.mapEdgeSet).trans theta_realization.actualSurplus

/-- Math Workspace anchor: h-ec345fe1942ea2a8 -/
theorem fourThetaCore_count : Nat.card FourThetaCore=6 :=
  (Nat.card_congr fourThetaCore_equiv).symm.trans fourFiveEdgeGraph_count

end
end MathLibrary.AnalyticCombinatorics
