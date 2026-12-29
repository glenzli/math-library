import MathLibrary.AnalyticCombinatorics.UnicyclicExactLaw

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type}

/-- A graph consisting of a single actual edge and isolated vertices has
exactly these reachable pairs. Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdge_reachable_cases (x y a b : V) (h : (edge x y).Reachable a b) :
    a=b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl rfl
  | cons h p ih =>
    rw [edge_adj] at h
    rcases h.1 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases ih with he|⟨he,hf⟩|⟨he,hf⟩ <;> aesop

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdge_acyclic (x y : V) (h : x≠y) : (edge x y).IsAcyclic := by
  have hn : ¬(⊥ : SimpleGraph V).Reachable x y := by simpa [reachable_bot] using h
  simpa [edge] using (isAcyclic_bot (V:=V)).isAcyclic_sup_fromEdgeSet_of_not_reachable hn

/-- Choose the omitted root x and the root y to which its one extra vertex
is attached. Every other labelled vertex is its own singleton rooted tree. Math Workspace anchor: h-1101a23abe682d3b -/
def singleEdgeRootedForest [Fintype V] (x y : V) (h : x≠y) : RootedForest V := by
  classical
  refine ⟨(edge x y,univ.erase x),singleEdge_acyclic x y h,?_,?_⟩
  · intro a ha b hb hr
    have ha' : a≠x := (mem_erase.mp ha).1
    have hb' : b≠x := (mem_erase.mp hb).1
    rcases singleEdge_reachable_cases x y a b hr with hab|⟨hae,_⟩|⟨_,hbe⟩
    · exact hab
    · exact (ha' hae).elim
    · exact (hb' hbe).elim
  · intro C
    obtain ⟨a,ha⟩ := C.nonempty_supp
    by_cases hx : a=x
    · subst a
      refine ⟨y,mem_erase.mpr ⟨h.symm,mem_univ _⟩,?_⟩
      have hxy : (edge x y).Adj x y := (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩
      rw [ConnectedComponent.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.sound hxy.reachable.symm).trans ha
    · exact ⟨a,mem_erase.mpr ⟨hx,mem_univ _⟩,ha⟩

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeRootedForest_roots [Fintype V] [DecidableEq V] (x y : V) (h : x≠y) :
    (singleEdgeRootedForest x y h).val.2=univ.erase x := by
  ext u
  simp [singleEdgeRootedForest]

/-- Math Workspace anchor: h-1101a23abe682d3b -/
def singleEdgeForestChoice (n : ℕ) (q : DistinctOrderedPairs (Fin n)) :
    RootedForestWithK (Fin n) (n-1) := by
  refine ⟨singleEdgeRootedForest q.val.1 q.val.2 q.property,?_⟩
  rw [rootedForest_components_card,singleEdgeRootedForest_roots]
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeForestChoice_injective (n : ℕ) : Function.Injective (singleEdgeForestChoice n) := by
  intro p q he
  have hp : (singleEdgeForestChoice n p).val.val.2=univ.erase p.val.1 :=
    singleEdgeRootedForest_roots p.val.1 p.val.2 p.property
  have hq : (singleEdgeForestChoice n q).val.val.2=univ.erase q.val.1 :=
    singleEdgeRootedForest_roots q.val.1 q.val.2 q.property
  have hroot : (univ.erase p.val.1 : Finset (Fin n))=univ.erase q.val.1 :=
    hp.symm.trans ((congrArg (fun A : RootedForestWithK (Fin n) (n-1) => A.val.val.2) he).trans hq)
  have hx : p.val.1=q.val.1 := by
    by_contra hn
    have hm : p.val.1∈(univ.erase q.val.1 : Finset (Fin n)) := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [←hroot] at hm
    exact (mem_erase.mp hm).1 rfl
  have hg : edge p.val.1 p.val.2=edge q.val.1 q.val.2 :=
    congrArg (fun A : RootedForestWithK (Fin n) (n-1) => A.val.val.1) he
  have hadj : (edge q.val.1 q.val.2).Adj p.val.1 p.val.2 := hg ▸
    (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,p.property⟩
  rw [edge_adj] at hadj
  have hy : p.val.2=q.val.2 := by
    rcases hadj.1 with ⟨_,h⟩|⟨h,_⟩
    · exact h
    · exact (q.property (hx.symm.trans h)).elim
  exact Subtype.ext (Prod.ext hx hy)

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeForest_graph_eq (n : ℕ) (hn : 2≤n)
    (A : RootedForestWithK (Fin n) (n-1)) :
    ∃ x y : Fin n, x≠y ∧ A.val.val.1=edge x y := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have h := forestEdge_count A.val.property.1
  change Nat.card A.val.val.1.edgeSet+Nat.card A.val.val.1.ConnectedComponent=Nat.card (Fin n) at h
  rw [A.property,Nat.card_fin] at h
  have he : A.val.val.1.edgeFinset.card=1 := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card]
    omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp he
  have he' : e∈A.val.val.1.edgeSet := mem_edgeFinset.mp (by rw [he]; simp)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : x≠y := (show A.val.val.1.Adj x y from he').ne
    refine ⟨x,y,hxy,edgeSet_inj.mp ?_⟩
    rw [edge_edgeSet_of_ne hxy]
    ext z
    rw [←mem_edgeFinset,he,Finset.mem_singleton,Set.mem_singleton_iff]

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeForest_roots_eq (n : ℕ) (hn : 2≤n)
    (A : RootedForestWithK (Fin n) (n-1)) :
    ∃ x : Fin n, A.val.val.2=univ.erase x := by
  classical
  have hc := rootedForest_components_card A.val
  rw [A.property] at hc
  have h : (A.val.val.2ᶜ).card=1 := by
    rw [Finset.card_compl,Fintype.card_fin,←hc]
    omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x,?_⟩
  ext y
  have he : y∉A.val.val.2 ↔ y=x := by
    rw [←Finset.mem_compl,hx,mem_singleton]
  rw [mem_erase]
  simp only [mem_univ,and_true]
  simpa only [not_not] using not_congr he

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeForestChoice_surjective (n : ℕ) (hn : 2≤n) :
    Function.Surjective (singleEdgeForestChoice n) := by
  classical
  intro A
  obtain ⟨a,b,hab,hg⟩ := singleEdgeForest_graph_eq n hn A
  obtain ⟨x,hx⟩ := singleEdgeForest_roots_eq n hn A
  obtain ⟨y,hy,hyr⟩ := A.val.property.2.2 (A.val.val.1.connectedComponentMk x)
  have hyx : y≠x := by rw [hx] at hy; exact (mem_erase.mp hy).1
  have hr : A.val.val.1.Reachable y x := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hyr)
  rw [hg] at hr
  rcases singleEdge_reachable_cases a b y x hr with he|⟨hya,hxb⟩|⟨hyb,hxa⟩
  · exact (hyx he).elim
  · have hxy : x≠y := hyx.symm
    refine ⟨⟨(x,y),hxy⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change edge x y=A.val.val.1
      rw [hxb,hya,hg,edge_comm]
    · exact (singleEdgeRootedForest_roots x y hxy).trans hx.symm
  · have hxy : x≠y := hyx.symm
    refine ⟨⟨(x,y),hxy⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change edge x y=A.val.val.1
      rw [hxa,hyb,hg]
    · exact (singleEdgeRootedForest_roots x y hxy).trans hx.symm

/-- No EGF: a genuine (n-1)-root forest corresponds exactly to a choice of
the single nonroot label and its distinct attachment root. Math Workspace anchor: h-1101a23abe682d3b -/
def singleEdgeForestEquiv (n : ℕ) (hn : 2≤n) :
    DistinctOrderedPairs (Fin n) ≃ RootedForestWithK (Fin n) (n-1) :=
  Equiv.ofBijective (singleEdgeForestChoice n)
    ⟨singleEdgeForestChoice_injective n,singleEdgeForestChoice_surjective n hn⟩

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem singleEdgeForest_card (n : ℕ) (hn : 2≤n) :
    Nat.card (RootedForestWithK (Fin n) (n-1))=n*(n-1) := by
  rw [←Nat.card_congr (singleEdgeForestEquiv n hn),distinctOrderedPairs_card]

/-- The unique true all-root forest, with each label an isolated vertex. Math Workspace anchor: h-1101a23abe682d3b -/
def allRootForest (n : ℕ) : RootedForestWithK (Fin n) n := by
  classical
  let A : RootedForest (Fin n) :=
    ⟨(⊥,univ),isAcyclic_bot,fun a _ b _ hr => reachable_bot.mp hr,fun C => by
      obtain ⟨u,hu⟩ := C.nonempty_supp
      exact ⟨u,mem_univ _,hu⟩⟩
  refine ⟨A,?_⟩
  rw [rootedForest_components_card]
  change (univ : Finset (Fin n)).card=n
  simp

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem allRootForest_unique (n : ℕ) (hn : 0<n)
    (A : RootedForestWithK (Fin n) n) : A=allRootForest n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := forestEdge_count A.val.property.1
  change Nat.card A.val.val.1.edgeSet+Nat.card A.val.val.1.ConnectedComponent=Nat.card (Fin n) at h
  rw [A.property,Nat.card_fin] at h
  have he : A.val.val.1.edgeFinset.card=0 := by
    rw [edgeFinset_card,←Nat.card_eq_fintype_card]
    omega
  have hg : A.val.val.1=⊥ := edgeFinset_inj.mp ((card_eq_zero.mp he).trans edgeFinset_bot.symm)
  have hc := rootedForest_components_card A.val
  rw [A.property] at hc
  have hroot : A.val.val.2=univ := eq_univ_of_card _ (hc.symm.trans (Fintype.card_fin n).symm)
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hg hroot

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem allRootForest_card (n : ℕ) (hn : 0<n) :
    Nat.card (RootedForestWithK (Fin n) n)=1 := by
  letI : Unique (RootedForestWithK (Fin n) n) :=
    ⟨⟨allRootForest n⟩,allRootForest_unique n hn⟩
  exact Nat.card_unique

/-- Direct actual finite count of orders of the component roots.
No coefficient extraction, formal series or analytic theorem is used. Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclic_marked_by_root_forests (n k : ℕ) (hk : 3≤k) :
    2*k*unicyclicCount n k =
      k.factorial*Nat.card (RootedForestWithK (Fin n) k) := by
  classical
  letI : Finite (UnorderedDecorated rootedTreeClass (univ : Finset (Fin n)) k) :=
    unorderedDecorated_finite _ _ _
  letI : Finite (RootedForestWithK (Fin n) k) :=
    Finite.of_equiv _ (rootedForestWithK_equiv (U:=Fin n) k)
  letI : Fintype (RootedForestWithK (Fin n) k) := Fintype.ofFinite _
  rw [←markedUnicyclic_card,Nat.card_congr (markedUnicyclicSequenceEquiv k hk),
    ←Nat.card_congr (sequenceLengthEquiv (V:=Fin n) k (by omega)),
    Nat.card_eq_fintype_card,Fintype.card_sigma]
  have he (A : RootedForestWithK (Fin n) k) : Fintype.card ↥A.val.val.2=k := by
    rw [Fintype.card_coe,←rootedForest_components_card A.val,A.property]
  have hc (A : RootedForestWithK (Fin n) k) : Fintype.card (Fin k ≃ ↥A.val.val.2)=k.factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (he A)).symm,Fintype.card_fin]
  simp only [hc,sum_const,nsmul_eq_mul,card_univ]
  rw [←Nat.card_eq_fintype_card,mul_comm]
  rfl

/-- Four choices of the vertex missing from the triangle and three choices
of its genuine attachment point. Each triangle orientation order has 3!=6
choices, exactly the six marks on that same triangle. Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFour_triangle_direct : unicyclicCount 4 3=4*3 := by
  have he := unicyclic_marked_by_root_forests 4 3 (by decide)
  change 2*3*unicyclicCount 4 3=((3:ℕ).factorial)*Nat.card (RootedForestWithK (Fin 4) (4-1)) at he
  rw [singleEdgeForest_card 4 (by decide)] at he
  norm_num at he
  omega

/-- For the full circle the root forest consists solely of the n singleton
labelled vertices. The actual orders are the n! permutations, divided by
the 2n possible marks of each graph. Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFull_count_direct (n : ℕ) (hn : 3≤n) :
    2*n*unicyclicCount n n=n.factorial := by
  rw [unicyclic_marked_by_root_forests n n hn,allRootForest_card n (by omega),mul_one]

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFour_square_direct : unicyclicCount 4 4=3 := by
  have he := unicyclicFull_count_direct 4 (by decide)
  norm_num at he
  omega

/-- First independent computation: the exact formula from Lagrange inversion. Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFour_triangle_formula : unicyclicCount 4 3=12 := by
  have h := unicyclicCount_formula 4 3 (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFour_square_formula : unicyclicCount 4 4=3 := by
  have h := unicyclicCount_formula 4 4 (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Math Workspace anchor: h-1101a23abe682d3b -/
theorem unicyclicFour_two_methods :
    unicyclicCount 4 3=12 ∧ unicyclicCount 4 4=3 ∧
    unicyclicCount 4 3=4*3 ∧ 2*4*unicyclicCount 4 4=(4:ℕ).factorial :=
  ⟨unicyclicFour_triangle_formula,unicyclicFour_square_formula,
   unicyclicFour_triangle_direct,unicyclicFull_count_direct 4 (by decide)⟩

end
end MathLibrary.AnalyticCombinatorics
