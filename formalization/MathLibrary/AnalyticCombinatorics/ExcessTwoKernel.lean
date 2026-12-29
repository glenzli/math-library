import MathLibrary.AnalyticCombinatorics.BicyclicKernelClassification
import Mathlib.Data.Multiset.Bind

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical

/-- Actual active labels and actual multiset of unordered edge tokens.
Parallel edges are separate occurrences and a loop has two endpoints. Math Workspace anchor: h-75ac4f1d540cb8eb -/
structure ExcessReductionState (n : ℕ) where
  vertices : Finset (Fin n)
  edges : Multiset (Sym2 (Fin n))

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessEndpoints {n : ℕ} (S : ExcessReductionState n) : Multiset (Fin n) :=
  S.edges.bind Sym2.toMultiset

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessStateDegree {n : ℕ} (S : ExcessReductionState n) (a : Fin n) : ℕ :=
  (excessEndpoints S).count a

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessWellFormed {n : ℕ} (S : ExcessReductionState n) : Prop :=
  ∀ a∈excessEndpoints S,a∈S.vertices

/-- This is the genuine starting state of a finite simple graph. Math Workspace anchor: h-75ac4f1d540cb8eb -/
noncomputable def excessGraphState {n : ℕ} (G : SimpleGraph (Fin n)) :
    ExcessReductionState n := ⟨univ,G.edgeFinset.val⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessGraphState_valid {n : ℕ} (G : SimpleGraph (Fin n)) :
    excessWellFormed (excessGraphState G) := by
  intro a _
  exact mem_univ a

/-- Exact leaf deletion and degree-two suppression. The remainder uses no
removed label, and the endpoint labels of the erased edge tokens survive.
The two removed occurrences may correspond to equal unordered pairs;
their replacement can be a loop or an existing parallel edge. Math Workspace anchor: h-75ac4f1d540cb8eb -/
inductive ExcessReductionStep {n : ℕ} :
    ExcessReductionState n → ExcessReductionState n → Prop
  | leaf (V : Finset (Fin n)) (E : Multiset (Sym2 (Fin n))) (x a : Fin n)
      (hx : x∈V) (ha : a∈V.erase x)
      (hE : excessWellFormed ⟨V.erase x,E⟩) :
      ExcessReductionStep ⟨V,s(x,a)::ₘE⟩ ⟨V.erase x,E⟩
  | suppress (V : Finset (Fin n)) (E : Multiset (Sym2 (Fin n))) (x a b : Fin n)
      (hx : x∈V) (ha : a∈V.erase x) (hb : b∈V.erase x)
      (hE : excessWellFormed ⟨V.erase x,E⟩) :
      ExcessReductionStep ⟨V,s(x,a)::ₘs(x,b)::ₘE⟩ ⟨V.erase x,s(a,b)::ₘE⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessLeaf_actualDegree {n : ℕ} (V : Finset (Fin n))
    (E : Multiset (Sym2 (Fin n))) (x a : Fin n)
    (ha : a∈V.erase x) (hE : excessWellFormed ⟨V.erase x,E⟩) :
    excessStateDegree ⟨V,s(x,a)::ₘE⟩ x=1 := by
  have hn : x≠a := (mem_erase.mp ha).1.symm
  have hz : x∉E.bind Sym2.toMultiset := by
    intro hc
    exact (mem_erase.mp (hE x hc)).1 rfl
  have hc : (E.bind Sym2.toMultiset).count x=0 := Multiset.count_eq_zero_of_notMem hz
  simp [excessStateDegree,excessEndpoints,Multiset.cons_bind,Sym2.toMultiset,hc,hn]

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessSuppress_actualDegree {n : ℕ} (V : Finset (Fin n))
    (E : Multiset (Sym2 (Fin n))) (x a b : Fin n)
    (ha : a∈V.erase x) (hb : b∈V.erase x)
    (hE : excessWellFormed ⟨V.erase x,E⟩) :
    excessStateDegree ⟨V,s(x,a)::ₘs(x,b)::ₘE⟩ x=2 := by
  have hna : x≠a := (mem_erase.mp ha).1.symm
  have hnb : x≠b := (mem_erase.mp hb).1.symm
  have hz : x∉E.bind Sym2.toMultiset := by
    intro hc
    exact (mem_erase.mp (hE x hc)).1 rfl
  have hc : (E.bind Sym2.toMultiset).count x=0 := Multiset.count_eq_zero_of_notMem hz
  simp [excessStateDegree,excessEndpoints,Multiset.cons_bind,Sym2.toMultiset,hc,hna,hnb]

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessStep_vertexEdgeCounts {n : ℕ} {A B : ExcessReductionState n}
    (h : ExcessReductionStep A B) :
    B.vertices.card+1=A.vertices.card ∧ B.edges.card+1=A.edges.card := by
  cases h with
  | leaf V E x a hx ha hE =>
    exact ⟨card_erase_add_one hx,by simp⟩
  | suppress V E x a b hx ha hb hE =>
    exact ⟨card_erase_add_one hx,by simp⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessStep_targetValid {n : ℕ} {A B : ExcessReductionState n}
    (h : ExcessReductionStep A B) : excessWellFormed B := by
  cases h with
  | leaf _ _ _ _ _ _ hE => exact hE
  | suppress V E x a b hx ha hb hE =>
    intro y hy
    change y∈(s(a,b)::ₘE).bind Sym2.toMultiset at hy
    rw [Multiset.cons_bind,Multiset.mem_add] at hy
    rcases hy with hy|hy
    · rw [Sym2.mem_toMultiset,Sym2.mem_iff] at hy
      rcases hy with rfl|rfl <;> assumption
    · exact hE y hy

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def ExcessReductionTrace {n : ℕ} :=
  @Relation.ReflTransGen (ExcessReductionState n) ExcessReductionStep

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTrace_surplus {n : ℕ} {A B : ExcessReductionState n}
    (h : ExcessReductionTrace A B) (he : A.edges.card=A.vertices.card+2) :
    B.edges.card=B.vertices.card+2 := by
  induction h with
  | refl => exact he
  | tail _ hs ih =>
    obtain ⟨hv,he'⟩ := excessStep_vertexEdgeCounts hs
    omega

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTrace_valid {n : ℕ} {A B : ExcessReductionState n}
    (h : ExcessReductionTrace A B) (ha : excessWellFormed A) :
    excessWellFormed B := by
  induction h with
  | refl => exact ha
  | tail _ hs _ => exact excessStep_targetValid hs

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessStateHandshake {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) :
    (∑ a∈S.vertices,excessStateDegree S a)=2*S.edges.card := by
  unfold excessStateDegree
  rw [Multiset.sum_count_eq_card hw,excessEndpoints,Multiset.card_bind]
  simp [Sym2.card_toMultiset,Nat.mul_comm]

/-- The underlying true simple connectivity relation of a multigraph on
its active labels; loops do not join distinct vertices. Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessUnderlying {n : ℕ} (S : ExcessReductionState n) :
    SimpleGraph ↥S.vertices where
  Adj a b := a≠b ∧ s(a.val,b.val)∈S.edges
  symm a b h := ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
instance excessUnderlyingDecidable {n : ℕ} (S : ExcessReductionState n) :
    DecidableRel (excessUnderlying S).Adj := fun a b=>by unfold excessUnderlying; infer_instance

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessEndpoint_degreePos {n : ℕ} (S : ExcessReductionState n)
    {x : Fin n} {e : Sym2 (Fin n)}
    (he : e∈S.edges) (hx : x∈e) : 0<excessStateDegree S x := by
  apply Multiset.count_pos.mpr
  exact Multiset.mem_bind.mpr ⟨e,he,Sym2.mem_toMultiset.mpr hx⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessConnected_degreePos {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (hc : (excessUnderlying S).Connected)
    (he : 0<S.edges.card) (x : Fin n) (hx : x∈S.vertices) :
    0<excessStateDegree S x := by
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : a∈S.vertices := hw a (Multiset.mem_bind.mpr
      ⟨s(a,b),he,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left _ _)⟩)
    by_cases h : x=a
    · subst a
      exact excessEndpoint_degreePos S he (Sym2.mem_mk_left _ _)
    · have hne : (⟨x,hx⟩ : ↥S.vertices)≠⟨a,ha⟩ := fun h' => h (congrArg Subtype.val h')
      obtain ⟨z,hz⟩ := (hc.preconnected ⟨x,hx⟩ ⟨a,ha⟩).nonempty_neighborSet_left hne
      change (⟨x,hx⟩ : ↥S.vertices)≠z ∧ s(x,z.val)∈S.edges at hz
      exact excessEndpoint_degreePos S hz.2 (Sym2.mem_mk_left _ _)

/-- The terminal kernel has no remaining degree-one or degree-two
vertices: all such vertices have been removed/suppressed. Its positive
degrees follow from actual connectedness and positive edge count. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTerminal_minDegree {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (hc : (excessUnderlying S).Connected)
    (he : S.edges.card=S.vertices.card+2)
    (hterm : ∀ a∈S.vertices,excessStateDegree S a≠1 ∧ excessStateDegree S a≠2) :
    ∀ a∈S.vertices,3≤excessStateDegree S a := by
  intro a ha
  have hp := excessConnected_degreePos S hw hc (by omega) a ha
  have ht := hterm a ha
  omega

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTwo_fourBound {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (he : S.edges.card=S.vertices.card+2)
    (hd : ∀ a∈S.vertices,3≤excessStateDegree S a) :
    S.vertices.card≤4 := by
  have hh : (∑ a∈S.vertices,3)≤∑ a∈S.vertices,excessStateDegree S a :=
    sum_le_sum (fun a ha=>hd a ha)
  rw [excessStateHandshake S hw,he,sum_const,nsmul_eq_mul] at hh
  change S.vertices.card*3≤2*(S.vertices.card+2) at hh
  omega

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTwo_fourRegular {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (he : S.edges.card=S.vertices.card+2)
    (hd : ∀ a∈S.vertices,3≤excessStateDegree S a)
    (hv : S.vertices.card=4) : ∀ a∈S.vertices,excessStateDegree S a=3 := by
  intro a ha
  have hs : ∑ x∈S.vertices,excessStateDegree S x=12 := by
    rw [excessStateHandshake S hw,he,hv]
  have hl : (∑ _x∈S.vertices.erase a,3)≤∑ x∈S.vertices.erase a,excessStateDegree S x :=
    sum_le_sum (fun x hx=>hd x (mem_erase.mp hx).2)
  have hc : (S.vertices.erase a).card+1=4 := by
    rw [card_erase_add_one ha,hv]
  rw [sum_const,nsmul_eq_mul] at hl
  have hsum := sum_erase_add S.vertices (fun x=>excessStateDegree S x) ha
  rw [hs] at hsum
  change (S.vertices.erase a).card*3≤∑ x∈S.vertices.erase a,excessStateDegree S x at hl
  change (∑ x∈S.vertices.erase a,excessStateDegree S x)+excessStateDegree S a=12 at hsum
  have ha3 := hd a ha
  omega

/-- The exact excess-two assertion applied to an actual connected simple
graph and an actual finite trace of the prescribed operations, stopped at
its connected kernel. No general uniqueness/existence assertion of 18.1
is presupposed. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTwo_reducedKernel {n : ℕ} (G : SimpleGraph (Fin n))
    (_hG : G.Connected) (he : Nat.card G.edgeSet=n+2)
    (K : ExcessReductionState n) (h : ExcessReductionTrace (excessGraphState G) K)
    (hc : (excessUnderlying K).Connected)
    (hterm : ∀ a∈K.vertices,excessStateDegree K a≠1 ∧ excessStateDegree K a≠2) :
    K.edges.card=K.vertices.card+2 ∧ K.vertices.card≤4 ∧
      (K.vertices.card=4 → ∀ a∈K.vertices,excessStateDegree K a=3) := by
  have hs : (excessGraphState G).edges.card=(excessGraphState G).vertices.card+2 := by
    change G.edgeFinset.card=(univ : Finset (Fin n)).card+2
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,he,card_univ,Fintype.card_fin]
  have hk := excessTrace_surplus h hs
  have hw := excessTrace_valid h (excessGraphState_valid G)
  have hd := excessTerminal_minDegree K hw hc hk hterm
  exact ⟨hk,excessTwo_fourBound K hw hk hd,excessTwo_fourRegular K hw hk hd⟩

/-- Reachability survives an onto vertex map that sends every adjacent
pair either to one vertex or to an adjacent pair. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessConnected_of_collapse {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : A→B) (hf : Function.Surjective f)
    (hadj : ∀ {a b},G.Adj a b→f a=f b ∨ H.Adj (f a) (f b))
    (hc : G.Connected) : H.Connected := by
  have hmap : ∀ {a b},G.Walk a b→H.Reachable (f a) (f b) := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | cons h p ih =>
      rcases hadj h with he|he
      · simpa only [he] using ih
      · exact he.reachable.trans ih
  obtain ⟨a⟩ := hc.nonempty
  refine (connected_iff_exists_forall_reachable _).2 ⟨f a,?_⟩
  intro b
  obtain ⟨x,rfl⟩ := hf b
  obtain ⟨p⟩ := hc.preconnected a x
  exact hmap p

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessCollapseLabel {n : ℕ} (V : Finset (Fin n)) (x a : Fin n)
    (ha : a∈V.erase x) : ↥V→↥(V.erase x) :=
  fun u=>if h : u.val=x then ⟨a,ha⟩ else ⟨u.val,mem_erase.mpr ⟨h,u.prop⟩⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessCollapse_surjective {n : ℕ} (V : Finset (Fin n)) (x a : Fin n)
    (ha : a∈V.erase x) : Function.Surjective (excessCollapseLabel V x a ha) := by
  intro u
  refine ⟨⟨u.val,(mem_erase.mp u.prop).2⟩,Subtype.ext ?_⟩
  simp [excessCollapseLabel,(mem_erase.mp u.prop).1]

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessCollapse_residual {n : ℕ} {V : Finset (Fin n)} {x a : Fin n}
    (ha : a∈V.erase x) {E : Multiset (Sym2 (Fin n))}
    (hw : excessWellFormed ⟨V.erase x,E⟩) {u v : ↥V}
    (huv : u≠v) (he : s(u.val,v.val)∈E) :
    (excessCollapseLabel V x a ha u≠excessCollapseLabel V x a ha v) ∧
      s((excessCollapseLabel V x a ha u).val,(excessCollapseLabel V x a ha v).val)∈E := by
  have hu : u.val∈V.erase x := hw _ (Multiset.mem_bind.mpr
    ⟨s(u.val,v.val),he,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left _ _)⟩)
  have hv : v.val∈V.erase x := hw _ (Multiset.mem_bind.mpr
    ⟨s(u.val,v.val),he,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right _ _)⟩)
  have hn : u.val≠v.val := fun h=>huv (Subtype.ext h)
  refine ⟨fun h=>hn ?_,?_⟩
  · simpa [excessCollapseLabel,(mem_erase.mp hu).1,(mem_erase.mp hv).1] using
      congrArg Subtype.val h
  · simpa [excessCollapseLabel,(mem_erase.mp hu).1,(mem_erase.mp hv).1] using he

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessCollapse_removed {n : ℕ} {V : Finset (Fin n)} {x a : Fin n}
    (ha : a∈V.erase x) {u v : ↥V} (he : s(u.val,v.val)=s(x,a)) :
    excessCollapseLabel V x a ha u=excessCollapseLabel V x a ha v := by
  apply Subtype.ext
  rw [Sym2.eq_iff] at he
  rcases he with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    simp [excessCollapseLabel,hu,hv,(mem_erase.mp ha).1]

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessCollapse_second {n : ℕ} {V : Finset (Fin n)} {x a b : Fin n}
    (ha : a∈V.erase x) (hb : b∈V.erase x) {u v : ↥V}
    (he : s(u.val,v.val)=s(x,b)) :
    s((excessCollapseLabel V x a ha u).val,(excessCollapseLabel V x a ha v).val)=s(a,b) := by
  rw [Sym2.eq_iff] at he
  rcases he with ⟨hu,hv⟩|⟨hu,hv⟩
  · simp [excessCollapseLabel,hu,hv,(mem_erase.mp hb).1]
  · simp [excessCollapseLabel,hu,hv,(mem_erase.mp hb).1,Sym2.eq_swap (a:=b) (b:=a)]

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessStep_connectivity {n : ℕ} {A B : ExcessReductionState n}
    (h : ExcessReductionStep A B) (hc : (excessUnderlying A).Connected) :
    (excessUnderlying B).Connected := by
  cases h with
  | leaf V E x a hx ha hw =>
    apply excessConnected_of_collapse (excessCollapseLabel V x a ha)
      (excessCollapse_surjective V x a ha) _ hc
    intro u v huv
    change u≠v ∧ s(u.val,v.val)∈s(x,a)::ₘE at huv
    rw [Multiset.mem_cons] at huv
    rcases huv with ⟨hn,he|he⟩
    · exact Or.inl (excessCollapse_removed ha he)
    · exact Or.inr (excessCollapse_residual ha hw hn he)
  | suppress V E x a b hx ha hb hw =>
    apply excessConnected_of_collapse (excessCollapseLabel V x a ha)
      (excessCollapse_surjective V x a ha) _ hc
    intro u v huv
    change u≠v ∧ s(u.val,v.val)∈s(x,a)::ₘs(x,b)::ₘE at huv
    rw [Multiset.mem_cons,Multiset.mem_cons] at huv
    rcases huv with ⟨hn,he|he|he⟩
    · exact Or.inl (excessCollapse_removed ha he)
    · by_cases hEq : excessCollapseLabel V x a ha u=excessCollapseLabel V x a ha v
      · exact Or.inl hEq
      · exact Or.inr ⟨hEq,Multiset.mem_cons.mpr (Or.inl (excessCollapse_second ha hb he))⟩
    · obtain ⟨hneq,hr⟩ := excessCollapse_residual ha hw hn he
      exact Or.inr ⟨hneq,Multiset.mem_cons.mpr (Or.inr hr)⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessGraphState_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.Connected) : (excessUnderlying (excessGraphState G)).Connected := by
  let f : Fin n→↥(excessGraphState G).vertices := fun a=>⟨a,mem_univ _⟩
  apply excessConnected_of_collapse f (fun u=>⟨u.val,Subtype.ext rfl⟩) _ hc
  intro a b hab
  refine Or.inr ⟨fun h=>G.ne_of_adj hab (congrArg Subtype.val h),?_⟩
  change s(a,b)∈G.edgeFinset
  exact mem_edgeFinset.mpr hab

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessResidual_valid {n : ℕ} {S : ExcessReductionState n} (hw : excessWellFormed S)
    (x : Fin n) (E : Multiset (Sym2 (Fin n))) (hsub : ∀ e∈E,e∈S.edges)
    (hz : (E.bind Sym2.toMultiset).count x=0) :
    excessWellFormed ⟨S.vertices.erase x,E⟩ := by
  intro a ha
  change a∈E.bind Sym2.toMultiset at ha
  have hnx : a≠x := by
    rintro rfl
    have hp := Multiset.count_pos.mpr ha
    omega
  obtain ⟨e,he,hmem⟩ := Multiset.mem_bind.mp ha
  exact mem_erase.mpr ⟨hnx,hw a (Multiset.mem_bind.mpr ⟨e,hsub e he,hmem⟩)⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTakeIncident {n : ℕ} (M : Multiset (Sym2 (Fin n))) (x : Fin n)
    (hp : 0<(M.bind Sym2.toMultiset).count x) :
    ∃ a E, s(x,a)::ₘE=M ∧ (∀ e∈E,e∈M) ∧ s(x,a)∈M := by
  obtain ⟨e,he,hx⟩ := Multiset.mem_bind.mp (Multiset.count_pos.mp hp)
  obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp hx)
  refine ⟨a,M.erase s(x,a),Multiset.cons_erase he,?_,he⟩
  exact fun e he'=>Multiset.mem_of_le (Multiset.erase_le _ _) he'

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessCons_count {n : ℕ} (x a : Fin n) (E : Multiset (Sym2 (Fin n))) :
    ((s(x,a)::ₘE).bind Sym2.toMultiset).count x=
      (if a=x then 2 else 1)+(E.bind Sym2.toMultiset).count x := by
  by_cases h : a=x
  · subst a
    simp [Multiset.cons_bind,Sym2.toMultiset]
  · simp [Multiset.cons_bind,Sym2.toMultiset,h,Ne.symm h]

/-- A single isolated loop could not be suppressed as a path, but it
cannot be the only incident edge at a vertex of a connected surplus-two
state. There remains an edge, hence another vertex, contradicting
connectedness of a loop-only vertex. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessLoopOnly_impossible {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (hc : (excessUnderlying S).Connected)
    (he : S.edges.card=S.vertices.card+2) {x : Fin n} (hx : x∈S.vertices)
    (E : Multiset (Sym2 (Fin n))) (hM : s(x,x)::ₘE=S.edges)
    (hz : (E.bind Sym2.toMultiset).count x=0) : False := by
  have hcard : E.card+1=S.edges.card := by rw [←hM,Multiset.card_cons]
  obtain ⟨e,hee⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<E.card by omega)
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : a∈S.vertices := hw a (Multiset.mem_bind.mpr
      ⟨s(a,b),by rw [←hM]; exact Multiset.mem_cons.mpr (Or.inr hee),
      Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left _ _)⟩)
    have hax : a≠x := by
      intro h
      have hm : a∈E.bind Sym2.toMultiset := Multiset.mem_bind.mpr
        ⟨s(a,b),hee,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left _ _)⟩
      rw [h] at hm
      have hp := Multiset.count_pos.mpr hm
      omega
    have hne : (⟨x,hx⟩ : ↥S.vertices)≠⟨a,ha⟩ := fun h=>hax (congrArg Subtype.val h).symm
    obtain ⟨w,hadj⟩ := (hc.preconnected ⟨x,hx⟩ ⟨a,ha⟩).nonempty_neighborSet_left hne
    change (⟨x,hx⟩ : ↥S.vertices)≠w ∧ s(x,w.val)∈S.edges at hadj
    rw [←hM,Multiset.mem_cons] at hadj
    rcases hadj with ⟨hn,hm|hm⟩
    · rw [Sym2.eq_iff] at hm
      exact hn (Subtype.ext (by tauto))
    · have hp := Multiset.count_pos.mpr (Multiset.mem_bind.mpr
        ⟨s(x,w.val),hm,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left _ _)⟩ :
        x∈E.bind Sym2.toMultiset)
      omega

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessReducible_step {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (hc : (excessUnderlying S).Connected)
    (he : S.edges.card=S.vertices.card+2) (x : Fin n) (hx : x∈S.vertices)
    (hd : excessStateDegree S x=1 ∨ excessStateDegree S x=2) :
    ∃ B,ExcessReductionStep S B := by
  obtain ⟨a,E,hM,hsub,hinc⟩ := excessTakeIncident S.edges x (by
    change 0<excessStateDegree S x; omega)
  have hcount : excessStateDegree S x=(if a=x then 2 else 1)+(E.bind Sym2.toMultiset).count x := by
    unfold excessStateDegree excessEndpoints
    rw [←hM,excessCons_count]
  have hax : a≠x := by
    intro h
    subst a
    rw [if_pos rfl] at hcount
    exact excessLoopOnly_impossible S hw hc he hx E hM (by omega)
  rw [if_neg hax] at hcount
  have ha : a∈S.vertices.erase x := mem_erase.mpr ⟨hax,hw a (Multiset.mem_bind.mpr
    ⟨s(x,a),hinc,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right _ _)⟩)⟩
  rcases hd with hd|hd
  · have hz : (E.bind Sym2.toMultiset).count x=0 := by omega
    have hvalid := excessResidual_valid hw x E hsub hz
    refine ⟨⟨S.vertices.erase x,E⟩,?_⟩
    have hh : S=⟨S.vertices,s(x,a)::ₘE⟩ := by cases S; simp_all
    conv_lhs => rw [hh]
    exact ExcessReductionStep.leaf S.vertices E x a hx ha hvalid
  · obtain ⟨b,E',hM',hsub',hinc'⟩ := excessTakeIncident E x (by omega)
    have hc' : (E.bind Sym2.toMultiset).count x=
        (if b=x then 2 else 1)+(E'.bind Sym2.toMultiset).count x := by rw [←hM',excessCons_count]
    have hbx : b≠x := by intro h; rw [if_pos h] at hc'; omega
    rw [if_neg hbx] at hc'
    have hb : b∈S.vertices.erase x := mem_erase.mpr ⟨hbx,hw b (Multiset.mem_bind.mpr
      ⟨s(x,b),hsub _ hinc',Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right _ _)⟩)⟩
    have hvalid := excessResidual_valid hw x E' (fun e h=>hsub e (hsub' e h)) (by omega)
    refine ⟨⟨S.vertices.erase x,s(a,b)::ₘE'⟩,?_⟩
    have hh : S=⟨S.vertices,s(x,a)::ₘs(x,b)::ₘE'⟩ := by
      cases S
      simp_all
    conv_lhs => rw [hh]
    exact ExcessReductionStep.suppress S.vertices E' x a b hx ha hb hvalid

/-- Every connected surplus-two state admits a finite actual reduction
trace to a connected state with no remaining degree-one/two vertices. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTerminal_exists {n : ℕ} (S : ExcessReductionState n)
    (hw : excessWellFormed S) (hc : (excessUnderlying S).Connected)
    (he : S.edges.card=S.vertices.card+2) :
    ∃ K,ExcessReductionTrace S K ∧ excessWellFormed K ∧ (excessUnderlying K).Connected ∧
      K.edges.card=K.vertices.card+2 ∧
      ∀ a∈K.vertices,excessStateDegree K a≠1 ∧ excessStateDegree K a≠2 := by
  have aux : ∀ k, ∀ A : ExcessReductionState n,A.vertices.card=k →
      excessWellFormed A → (excessUnderlying A).Connected →
      A.edges.card=A.vertices.card+2 →
      ∃ K,ExcessReductionTrace A K ∧ excessWellFormed K ∧ (excessUnderlying K).Connected ∧
        K.edges.card=K.vertices.card+2 ∧
        ∀ a∈K.vertices,excessStateDegree K a≠1 ∧ excessStateDegree K a≠2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hcard ha hconn hex
      by_cases ht : ∀ a∈A.vertices,excessStateDegree A a≠1 ∧ excessStateDegree A a≠2
      · exact ⟨A,Relation.ReflTransGen.refl,ha,hconn,hex,ht⟩
      · push Not at ht
        obtain ⟨a,ha',hdeg⟩ := ht
        have hd := show excessStateDegree A a=1 ∨ excessStateDegree A a=2 by
          by_cases h : excessStateDegree A a=1
          · exact Or.inl h
          · exact Or.inr (hdeg h)
        obtain ⟨B,hs⟩ := excessReducible_step A ha hconn hex a ha' hd
        have hvc := (excessStep_vertexEdgeCounts hs).1
        have hbc := (excessStep_vertexEdgeCounts hs).2
        obtain ⟨K,hK,hwK,hcK,heK,htK⟩ := ih B.vertices.card (by omega)
          B rfl (excessStep_targetValid hs) (excessStep_connectivity hs hconn) (by omega)
        exact ⟨K,(Relation.ReflTransGen.single hs).trans hK,hwK,hcK,heK,htK⟩
  exact aux S.vertices.card S rfl hw hc he

/-- Existence of a genuine terminal kernel of an arbitrary connected
simple graph of surplus two, and its precise size/degree bound. Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessTwo_kernel_exists {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.Connected) (he : Nat.card G.edgeSet=n+2) :
    ∃ K,ExcessReductionTrace (excessGraphState G) K ∧
      (excessUnderlying K).Connected ∧ excessWellFormed K ∧
      K.edges.card=K.vertices.card+2 ∧
      (∀ a∈K.vertices,3≤excessStateDegree K a) ∧ K.vertices.card≤4 ∧
      (K.vertices.card=4→∀ a∈K.vertices,excessStateDegree K a=3) := by
  have hs : (excessGraphState G).edges.card=(excessGraphState G).vertices.card+2 := by
    change G.edgeFinset.card=(univ : Finset (Fin n)).card+2
    rw [edgeFinset_card,←Nat.card_eq_fintype_card,he,card_univ,Fintype.card_fin]
  obtain ⟨K,hK,hwK,hcK,heK,htK⟩ := excessTerminal_exists _
    (excessGraphState_valid G) (excessGraphState_connected G hc) hs
  have hd := excessTerminal_minDegree K hwK hcK heK htK
  exact ⟨K,hK,hcK,hwK,heK,hd,excessTwo_fourBound K hwK heK hd,
    excessTwo_fourRegular K hwK heK hd⟩

/-- Four-point K4 and four-cycle with one extra occurrence of each of two
opposite edges, as actual multigraphs. Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessFourComplete : ExcessReductionState 4 :=
  ⟨univ,([s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)] : List (Sym2 (Fin 4)))⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessFourParallel : ExcessReductionState 4 :=
  ⟨univ,([s(0,1),s(1,2),s(2,3),s(3,0),s(0,1),s(2,3)] : List (Sym2 (Fin 4)))⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessFourComplete_regular :
    excessFourComplete.vertices.card=4 ∧ excessFourComplete.edges.card=6 ∧
      ∀ a∈excessFourComplete.vertices,excessStateDegree excessFourComplete a=3 := by
  decide

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessFourParallel_regular :
    excessFourParallel.vertices.card=4 ∧ excessFourParallel.edges.card=6 ∧
      ∀ a∈excessFourParallel.vertices,excessStateDegree excessFourParallel a=3 := by
  decide

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessFourComplete_connected : (excessUnderlying excessFourComplete).Connected := by
  let v (a : Fin 4) : ↥excessFourComplete.vertices := ⟨a,mem_univ _⟩
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨v 0,?_⟩
  rintro ⟨a,ha⟩
  have hv : (⟨a,ha⟩ : ↥excessFourComplete.vertices)=v a := Subtype.ext rfl
  rw [hv]
  fin_cases a
  · exact Reachable.refl _
  all_goals apply Adj.reachable; decide

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessFourParallel_connected : (excessUnderlying excessFourParallel).Connected := by
  let v (a : Fin 4) : ↥excessFourParallel.vertices := ⟨a,mem_univ _⟩
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨v 0,?_⟩
  rintro ⟨a,ha⟩
  have hv : (⟨a,ha⟩ : ↥excessFourParallel.vertices)=v a := Subtype.ext rfl
  rw [hv]
  fin_cases a
  · exact Reachable.refl _
  · apply Adj.reachable; decide
  · exact (show (excessUnderlying excessFourParallel).Adj (v 0) (v 1) by decide).reachable.trans
      (show (excessUnderlying excessFourParallel).Adj (v 1) (v 2) by decide).reachable
  · apply Adj.reachable; decide

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessFour_not_isomorphic :
    ¬∃ f : Equiv.Perm (Fin 4),
      excessFourComplete.edges.map (Sym2.map f)=excessFourParallel.edges := by
  rintro ⟨f,h⟩
  have hn : excessFourComplete.edges.Nodup := by decide
  have hnot : ¬excessFourParallel.edges.Nodup := by decide
  apply hnot
  rw [←h]
  exact (Multiset.nodup_map_iff_of_injective (Sym2.map.injective f.injective)).mpr hn

/-- Both witnesses are eligible genuine kernels. In particular the doubled
opposite edges of the second witness arise by suppressing two degree-two
labels in an actual six-point simple graph. Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessParallelRemainder6 : Multiset (Sym2 (Fin 6)) :=
  ([s(0,1),s(1,2),s(2,3),s(3,0)] : List (Sym2 (Fin 6)))

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessParallelSource6 : ExcessReductionState 6 := ⟨univ,
  s(4,0)::ₘs(4,1)::ₘs(5,2)::ₘs(5,3)::ₘexcessParallelRemainder6⟩
/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessParallelMid6 : ExcessReductionState 6 := ⟨univ.erase 4,
  s(0,1)::ₘs(5,2)::ₘs(5,3)::ₘexcessParallelRemainder6⟩
/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
def excessParallelTerminal6 : ExcessReductionState 6 := ⟨(univ.erase 4).erase 5,
  s(2,3)::ₘs(0,1)::ₘexcessParallelRemainder6⟩

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallelSource6_simple :
    excessParallelSource6.edges.Nodup ∧ ∀ e∈excessParallelSource6.edges,¬e.IsDiag := by
  constructor
  · decide
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b => fin_cases a <;> fin_cases b <;> revert he <;> decide

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
noncomputable def excessParallelSourceGraph6 : SimpleGraph (Fin 6) :=
  fromEdgeSet (↑excessParallelSource6.edges.toFinset : Set (Sym2 (Fin 6)))

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallelSourceGraph6_exact :
    excessGraphState excessParallelSourceGraph6=excessParallelSource6 := by
  have hs : excessParallelSourceGraph6.edgeFinset=excessParallelSource6.edges.toFinset := by
    ext e
    rw [mem_edgeFinset,excessParallelSourceGraph6,edgeSet_fromEdgeSet]
    simp only [Set.mem_diff,Finset.mem_coe,Multiset.mem_toFinset,Sym2.mem_diagSet]
    exact ⟨And.left,fun h=>⟨h,excessParallelSource6_simple.2 e h⟩⟩
  unfold excessGraphState
  rw [hs,Multiset.toFinset_val]
  exact congrArg (fun E=>ExcessReductionState.mk univ E)
    (Multiset.dedup_eq_self.mpr excessParallelSource6_simple.1)

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallel_reduction1 : ExcessReductionStep excessParallelSource6 excessParallelMid6 := by
  exact ExcessReductionStep.suppress univ (s(5,2)::ₘs(5,3)::ₘexcessParallelRemainder6)
    4 0 1 (by decide) (by decide) (by decide) (by
      intro a ha
      fin_cases a <;> revert ha <;> decide)

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallel_reduction2 : ExcessReductionStep excessParallelMid6 excessParallelTerminal6 := by
  have h1 : excessParallelMid6=⟨univ.erase 4,
      s(5,2)::ₘs(5,3)::ₘs(0,1)::ₘexcessParallelRemainder6⟩ := by
    simp [excessParallelMid6,Multiset.cons_swap]
  rw [h1]
  exact ExcessReductionStep.suppress (univ.erase 4) (s(0,1)::ₘexcessParallelRemainder6)
    5 2 3 (by decide) (by decide) (by decide) (by
      intro a ha
      fin_cases a <;> revert ha <;> decide)

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallelSource6_connected : (excessUnderlying excessParallelSource6).Connected := by
  let v (a : Fin 6) : ↥excessParallelSource6.vertices := ⟨a,mem_univ _⟩
  refine (connected_iff_exists_forall_reachable _).2 ⟨v 0,?_⟩
  rintro ⟨a,ha⟩
  have hv : (⟨a,ha⟩ : ↥excessParallelSource6.vertices)=v a := Subtype.ext rfl
  rw [hv]
  fin_cases a
  · exact Reachable.refl _
  · apply Adj.reachable; decide
  · exact (show (excessUnderlying excessParallelSource6).Adj (v 0) (v 1) by decide).reachable.trans
      (show (excessUnderlying excessParallelSource6).Adj (v 1) (v 2) by decide).reachable
  · apply Adj.reachable; decide
  · apply Adj.reachable; decide
  · exact (show (excessUnderlying excessParallelSource6).Adj (v 0) (v 3) by decide).reachable.trans
      (show (excessUnderlying excessParallelSource6).Adj (v 3) (v 5) by decide).reachable

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallelSourceGraph6_connected : excessParallelSourceGraph6.Connected := by
  have hc := excessParallelSource6_connected
  rw [←excessParallelSourceGraph6_exact] at hc
  apply excessConnected_of_collapse (fun a : ↥(excessGraphState excessParallelSourceGraph6).vertices=>a.val)
    (fun a=>⟨⟨a,mem_univ _⟩,rfl⟩) _ hc
  intro a b hab
  exact Or.inr (mem_edgeFinset.mp (show s(a.val,b.val)∈excessParallelSourceGraph6.edgeFinset from hab.2))

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallelSourceGraph6_surplus : Nat.card excessParallelSourceGraph6.edgeSet=6+2 := by
  have h := congrArg (fun S : ExcessReductionState 6=>S.edges.card) excessParallelSourceGraph6_exact
  change excessParallelSourceGraph6.edgeFinset.card=excessParallelSource6.edges.card at h
  rw [edgeFinset_card,←Nat.card_eq_fintype_card] at h
  exact h.trans (by decide)

/-- Math Workspace anchor: h-75ac4f1d540cb8eb -/
theorem excessParallel_realized :
    ExcessReductionTrace (excessGraphState excessParallelSourceGraph6) excessParallelTerminal6 ∧
      (excessUnderlying excessParallelTerminal6).Connected ∧
      excessParallelTerminal6.vertices.card=4 ∧ excessParallelTerminal6.edges.card=6 ∧
      (∀ a∈excessParallelTerminal6.vertices,excessStateDegree excessParallelTerminal6 a=3) ∧
      excessFourParallel.edges.map (Sym2.map (fun a : Fin 4=>a.castLE (by decide)))=
        excessParallelTerminal6.edges := by
  refine ⟨?_,excessStep_connectivity excessParallel_reduction2
    (excessStep_connectivity excessParallel_reduction1 excessParallelSource6_connected),
    by decide,by decide,by decide,by decide⟩
  rw [excessParallelSourceGraph6_exact]
  exact (Relation.ReflTransGen.single excessParallel_reduction1).tail excessParallel_reduction2

end MathLibrary.AnalyticCombinatorics
