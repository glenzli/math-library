import MathLibrary.AnalyticCombinatorics.UnicyclicFiveLaw
import Mathlib.Data.Sym.Card

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
attribute [local instance] unicyclicGraphFintype unicyclicLengthFintype
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Actual cycle edges are transported by a genuine graph isomorphism:
map the actual simple closed walk that witnesses membership. Math Workspace anchor: h-664bff8c0a6d401a -/
theorem cycleEdgesGraph_iso_forward (I : G ≃g H) {a b : V}
    (h : (cycleEdgesGraph G).Adj a b) :
    (cycleEdgesGraph H).Adj (I a) (I b) := by
  obtain ⟨x,p,hp,he⟩ := (cycleEdgesGraph_mem_iff_cycle G s(a,b)).mp h
  apply (cycleEdgesGraph_mem_iff_cycle H s(I a,I b)).mpr
  refine ⟨I x,p.map I.toHom,(Walk.map_isCycle_iff_of_injective I.injective).mpr hp,?_⟩
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(a,b),he,by simp [Sym2.map_mk]⟩

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem cycleEdgesGraph_iso_adj (I : G ≃g H) (a b : V) :
    (cycleEdgesGraph H).Adj (I a) (I b) ↔ (cycleEdgesGraph G).Adj a b := by
  constructor
  · intro h
    simpa using cycleEdgesGraph_iso_forward I.symm h
  · exact cycleEdgesGraph_iso_forward I

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def cycleEdgesGraphIso (I : G ≃g H) : cycleEdgesGraph G ≃g cycleEdgesGraph H :=
  { I.toEquiv with map_rel_iff' := fun {a b} => cycleEdgesGraph_iso_adj I a b }

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem cycleLength_iso (I : G ≃g H) : cycleLength G=cycleLength H :=
  Nat.card_congr (cycleEdgesGraphIso I).mapEdgeSet

/-- Relabel the actual full graph by a permutation of its labels. Math Workspace anchor: h-664bff8c0a6d401a -/
def unicyclicRelabel (n : ℕ) (e : Equiv.Perm (Fin n)) :
    UnicyclicGraph (Fin n) ≃ UnicyclicGraph (Fin n) where
  toFun P := ⟨P.val.comap e.symm,
    (SimpleGraph.Iso.comap e.symm P.val).connected_iff.mpr P.property.1,
    (Nat.card_congr (SimpleGraph.Iso.comap e.symm P.val).mapEdgeSet).trans P.property.2⟩
  invFun P := ⟨P.val.comap e,
    (SimpleGraph.Iso.comap e P.val).connected_iff.mpr P.property.1,
    (Nat.card_congr (SimpleGraph.Iso.comap e P.val).mapEdgeSet).trans P.property.2⟩
  left_inv P := by
    apply Subtype.ext
    ext a b
    simp
  right_inv P := by
    apply Subtype.ext
    ext a b
    simp

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicRelabel_length (n : ℕ) (e : Equiv.Perm (Fin n)) (P : UnicyclicGraph (Fin n)) :
    cycleLength (unicyclicRelabel n e P).val=cycleLength P.val :=
  cycleLength_iso (SimpleGraph.Iso.comap e.symm P.val)

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def unicyclicLengthRelabel (n k : ℕ) (e : Equiv.Perm (Fin n)) :
    UnicyclicGraphLength (Fin n) k ≃ UnicyclicGraphLength (Fin n) k :=
  Equiv.subtypeEquiv (unicyclicRelabel n e) (fun P => by
    rw [unicyclicRelabel_length])

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicRelabel_circle_adj (n k : ℕ) (e : Equiv.Perm (Fin n))
    (P : UnicyclicGraphLength (Fin n) k) (a b : Fin n) :
    (cycleEdgesGraph (unicyclicLengthRelabel n k e P).val.val).Adj (e a) (e b) ↔
      (cycleEdgesGraph P.val.val).Adj a b := by
  have h := cycleEdgesGraph_iso_adj (SimpleGraph.Iso.comap e.symm P.val.val).symm a b
  exact h

/-- Actual distinct unordered label pairs, no diagonal pairs. Math Workspace anchor: h-664bff8c0a6d401a -/
def CircleLabelPair (n : ℕ) := {p : Sym2 (Fin n) // ¬p.IsDiag}

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
@[implicit_reducible] def circleLabelPairFintype (n : ℕ) : Fintype (CircleLabelPair n) := by
  classical
  unfold CircleLabelPair
  infer_instance

attribute [local instance] circleLabelPairFintype

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def circleLabelPairMk (n : ℕ) (a b : Fin n) (h : a≠b) : CircleLabelPair n :=
  ⟨s(a,b),by simpa [Sym2.mk_isDiag_iff] using h⟩

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem circleLabelPair_card (n : ℕ) : Nat.card (CircleLabelPair n)=n.choose 2 := by
  classical
  unfold CircleLabelPair
  calc
    _ = Fintype.card {p : Sym2 (Fin n) // ¬p.IsDiag} := Nat.card_eq_fintype_card
    _ = _ := by rw [Sym2.card_subtype_not_diag,Fintype.card_fin]

/-- For a given actual circle length k and fixed pair p, the genuine
graph event that p is one of the unique circle edges. Math Workspace anchor: h-664bff8c0a6d401a -/
def CircleEdgeEvent (n k : ℕ) (p : CircleLabelPair n) :=
  {P : UnicyclicGraphLength (Fin n) k // p.val∈(cycleEdgesGraph P.val.val).edgeSet}

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
@[implicit_reducible] def circleEdgeEventFintype (n k : ℕ) (p : CircleLabelPair n) :
    Fintype (CircleEdgeEvent n k p) := by
  classical
  unfold CircleEdgeEvent
  infer_instance

attribute [local instance] circleEdgeEventFintype

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def circleEdgeEvent_relabel (n k : ℕ) (e : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a≠b)
    (i j : Fin n) (hij : i≠j) (ha : e a=i) (hb : e b=j) :
    CircleEdgeEvent n k (circleLabelPairMk n a b hab) ≃
      CircleEdgeEvent n k (circleLabelPairMk n i j hij) :=
  Equiv.subtypeEquiv (unicyclicLengthRelabel n k e) (fun P => by
    change (cycleEdgesGraph P.val.val).Adj a b ↔
      (cycleEdgesGraph (unicyclicLengthRelabel n k e P).val.val).Adj i j
    rw [←ha,←hb,unicyclicRelabel_circle_adj])

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem circleEdgeEvent_pair_card (n k : ℕ) (p q : CircleLabelPair n) :
    Nat.card (CircleEdgeEvent n k p)=Nat.card (CircleEdgeEvent n k q) := by
  rcases p with ⟨p,hp⟩
  rcases q with ⟨q,hq⟩
  revert hp hq
  induction p using Sym2.inductionOn with
  | _ a b =>
    induction q using Sym2.inductionOn with
    | _ i j =>
      intro hab hij
      have h₁ : a≠b := by simpa [Sym2.mk_isDiag_iff] using hab
      have h₂ : i≠j := by simpa [Sym2.mk_isDiag_iff] using hij
      obtain ⟨e,ha,hb⟩ := degreePair_relabel_exists h₁ h₂
      exact Nat.card_congr (circleEdgeEvent_relabel n k e a b h₁ i j h₂ ha hb)

/-- The real incidence set of graphs with one distinguished undirected
circle edge, counted first by graph and then by label pair. Math Workspace anchor: h-664bff8c0a6d401a -/
def CircleEdgeIncidence (n k : ℕ) :=
  Σ P : UnicyclicGraphLength (Fin n) k, (cycleEdgesGraph P.val.val).edgeSet

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def circleEdgeIncidenceEquiv (n k : ℕ) :
    CircleEdgeIncidence n k ≃ Σ p : CircleLabelPair n, CircleEdgeEvent n k p where
  toFun P := ⟨⟨P.2.val,(cycleEdgesGraph P.1.val.val).not_isDiag_of_mem_edgeSet P.2.property⟩,⟨P.1,P.2.property⟩⟩
  invFun P := ⟨P.2.val,⟨P.1.val,P.2.property⟩⟩
  left_inv P := by rcases P with ⟨G,e⟩; rfl
  right_inv P := by rcases P with ⟨e,G⟩; rfl

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem circleEdgeIncidence_card_graph (n k : ℕ) :
    Nat.card (CircleEdgeIncidence n k)=k*unicyclicCount n k := by
  classical
  unfold CircleEdgeIncidence unicyclicCount
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (P : UnicyclicGraphLength (Fin n) k) :
      Fintype.card (cycleEdgesGraph P.val.val).edgeSet=k := by
    rw [←Nat.card_eq_fintype_card]
    exact P.property
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  rw [←Nat.card_eq_fintype_card,mul_comm]
  rfl

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem circleEdgeIncidence_card_pair (n k : ℕ) (p : CircleLabelPair n) :
    Nat.card (CircleEdgeIncidence n k)=n.choose 2*Nat.card (CircleEdgeEvent n k p) := by
  classical
  rw [Nat.card_congr (circleEdgeIncidenceEquiv n k),Nat.card_eq_fintype_card,Fintype.card_sigma]
  have h (q : CircleLabelPair n) :
      Fintype.card (CircleEdgeEvent n k q)=Nat.card (CircleEdgeEvent n k p) := by
    rw [←Nat.card_eq_fintype_card,circleEdgeEvent_pair_card n k q p]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  rw [←Nat.card_eq_fintype_card,circleLabelPair_card]
  rfl

/-- Exact double count: each actual graph contributes its k true cycle
edges, and relabelling gives equal event counts at all n.choose 2 pairs. Math Workspace anchor: h-664bff8c0a6d401a -/
theorem circleEdge_double_count (n k : ℕ) (p : CircleLabelPair n) :
    n.choose 2*Nat.card (CircleEdgeEvent n k p)=k*unicyclicCount n k :=
  (circleEdgeIncidence_card_pair n k p).symm.trans (circleEdgeIncidence_card_graph n k)

/-- Joint statistic on the actual uniform graph: actual circle length
and the indicator that this fixed actual pair is a circle edge. Math Workspace anchor: h-664bff8c0a6d401a -/
def unicyclicCircleEdgeStatistic (n : ℕ) (p : CircleLabelPair n)
    (P : UnicyclicGraph (Fin n)) : ℕ×Bool :=
  (cycleLength P.val,decide (p.val∈(cycleEdgesGraph P.val).edgeSet))

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def unicyclicCircleEdgeJointPMF (n : ℕ) (hn : 3≤n) (p : CircleLabelPair n) : PMF (ℕ×Bool) :=
  (uniformUnicyclicGraphPMF n hn).map (unicyclicCircleEdgeStatistic n p)

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def CircleEdgeJointFiber (n k : ℕ) (p : CircleLabelPair n) :=
  {P : UnicyclicGraph (Fin n) // unicyclicCircleEdgeStatistic n p P=(k,true)}

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicCircleEdgeStatistic_eq (n k : ℕ) (p : CircleLabelPair n) (P : UnicyclicGraph (Fin n)) :
    unicyclicCircleEdgeStatistic n p P=(k,true) ↔
      cycleLength P.val=k ∧ p.val∈(cycleEdgesGraph P.val).edgeSet := by
  simp [unicyclicCircleEdgeStatistic]

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
def circleEdgeJointFiberEquiv (n k : ℕ) (p : CircleLabelPair n) :
    CircleEdgeJointFiber n k p ≃ CircleEdgeEvent n k p where
  toFun P := ⟨⟨P.val,((unicyclicCircleEdgeStatistic_eq n k p P.val).mp P.property).1⟩,
    ((unicyclicCircleEdgeStatistic_eq n k p P.val).mp P.property).2⟩
  invFun P := ⟨P.val.val,(unicyclicCircleEdgeStatistic_eq n k p P.val.val).mpr
    ⟨P.val.property,P.property⟩⟩
  left_inv P := by rcases P with ⟨G,h⟩; rfl
  right_inv P := by rcases P with ⟨⟨G,h⟩,he⟩; rfl

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicCircleEdge_joint_mass (n k : ℕ) (hn : 3≤n) (p : CircleLabelPair n) :
    (unicyclicCircleEdgeJointPMF n hn p (k,true)).toReal =
      (Nat.card (CircleEdgeEvent n k p):ℝ)/(Nat.card (UnicyclicGraph (Fin n)):ℝ) := by
  have h := uniformUnicyclicStatistic_real n hn (unicyclicCircleEdgeStatistic n p) (k,true)
  change (unicyclicCircleEdgeJointPMF n hn p (k,true)).toReal =
      (Nat.card (CircleEdgeJointFiber n k p):ℝ)/(Nat.card (UnicyclicGraph (Fin n)):ℝ) at h
  rw [h,Nat.card_congr (circleEdgeJointFiberEquiv n k p)]

/-- Genuine conditional probability as true joint mass divided by the
strictly positive actual circle-length mass. Math Workspace anchor: h-664bff8c0a6d401a -/
def unicyclicCircleEdgeConditional (n k : ℕ) (hn : 3≤n) (p : CircleLabelPair n) : ℝ :=
  (unicyclicCircleEdgeJointPMF n hn p (k,true)).toReal/(unicyclicLengthPMF n hn k).toReal

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicCircleEdgeConditional_formula (n k : ℕ) (hk : 3≤k) (hkn : k≤n)
    (p : CircleLabelPair n) :
    unicyclicCircleEdgeConditional n k (by omega) p=(k:ℝ)/(n.choose 2:ℝ) := by
  rw [unicyclicCircleEdgeConditional,unicyclicCircleEdge_joint_mass,unicyclicLengthPMF_real]
  haveI := unicyclicGraph_nonempty n (by omega)
  have htotal : 0<Nat.card (UnicyclicGraph (Fin n)) := Finite.card_pos
  have hkpos : 0<unicyclicCount n k := unicyclicCount_positive n k hk hkn
  have hcpos : 0<n.choose 2 := Nat.choose_pos (by omega)
  have htotal' : (Nat.card (UnicyclicGraph (Fin n)):ℝ)≠0 := by positivity
  have hcount' : (unicyclicCount n k:ℝ)≠0 := by positivity
  have hc' : (n.choose 2:ℝ)≠0 := by positivity
  rw [div_div_div_cancel_right₀ htotal' _ _]
  apply (div_eq_div_iff hcount' hc').mpr
  have h : (n.choose 2:ℝ)*(Nat.card (CircleEdgeEvent n k p):ℝ)=(k:ℝ)*(unicyclicCount n k:ℝ) := by
    exact_mod_cast circleEdge_double_count n k p
  simpa only [mul_comm] using h

/-- The textbook's labels 1 and 2 are indices 0 and 1 of Fin n. Math Workspace anchor: h-664bff8c0a6d401a -/
def circleLabelPair12 (n : ℕ) (hn : 2≤n) : CircleLabelPair n :=
  circleLabelPairMk n ⟨0,by omega⟩ ⟨1,by omega⟩ (by intro h; have he := congrArg Fin.val h; norm_num at he)

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicFive_triangle_edge_count :
    Nat.card (CircleEdgeEvent 5 3 (circleLabelPair12 5 (by decide)))=45 := by
  have h := circleEdge_double_count 5 3 (circleLabelPair12 5 (by decide))
  rw [unicyclicFive_count_three,show (5:ℕ).choose 2=10 by decide] at h
  change 10*Nat.card (CircleEdgeEvent 5 3 (circleLabelPair12 5 (by decide)))=450 at h
  omega

/-- Math Workspace anchor: h-664bff8c0a6d401a -/
theorem unicyclicFive_triangle_edge_probability :
    unicyclicCircleEdgeConditional 5 3 (by decide) (circleLabelPair12 5 (by decide))=3/10 := by
  rw [unicyclicCircleEdgeConditional_formula 5 3 (by decide) (by decide),show (5:ℕ).choose 2=10 by decide]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
