import MathLibrary.Logic.ForcingOrdinalPreservation

namespace MathLibrary.Logic.ForcingWellorder

open Set ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth (Extension)
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
universe u
variable {N P : Type u}
variable (A : Names N P)

/-- The actual two-child unordered-pair name, with the weakest condition. -/
def PairChildren (top : P) (a b : N) : Set (N × P) :=
  {(a,top),(b,top)}

theorem pair_value (G : Set P) (top : P) (htop : top ∈ G) (a b c : N)
    (hc : A.children c = PairChildren top a b) :
    value A G c = {value A G a,value A G b} := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_pair,mem_value]
  constructor
  · rintro ⟨ρ,r,hρ,_,he⟩
    rw [hc] at hρ
    rcases (show (ρ,r) = (a,top) ∨ (ρ,r) = (b,top) from by simpa [PairChildren] using hρ) with ha|hb
    · cases ha
      exact Or.inl he.symm
    · cases hb
      exact Or.inr he.symm
  · rintro (rfl|rfl)
    · exact ⟨a,top,by simp [hc,PairChildren],htop,rfl⟩
    · exact ⟨b,top,by simp [hc,PairChildren],htop,rfl⟩

/-- Exact recursive Kuratowski-pair code, not an assumption about its value. -/
def OrderedCode (top : P) (a b c : N) : Prop :=
  ∃ s t : N, A.children s = PairChildren top a a ∧
    A.children t = PairChildren top a b ∧
    A.children c = PairChildren top s t

theorem ordered_value (G : Set P) (top : P) (htop : top ∈ G) (a b c : N)
    (hc : OrderedCode A top a b c) :
    value A G c = ZFSet.pair (value A G a) (value A G b) := by
  obtain ⟨s,t,hs,ht,hc⟩ := hc
  rw [pair_value A G top htop s t c hc,pair_value A G top htop a a s hs,
      pair_value A G top htop a b t ht, ZFSet.pair_eq_singleton]
  rfl

/-- A name enumerator of all actual child entries, indexed by actual members
of the specified old ordinal. No proof of its old-model availability is
claimed from an external enumeration. -/
def Enumerates (a : N) (lam : ZFSet.{u}) (ρ : lam → N) (p : lam → P) : Prop :=
  A.children a = {pr | ∃ i : lam, pr = (ρ i,p i)}

/-- The source graph name is made of actual ordered-pair codes, with the
original entry's condition. -/
def GraphChildren (lam : ZFSet.{u}) (o : lam → N) (p : lam → P) : Set (N × P) :=
  {pr | ∃ i : lam, pr = (o i,p i)}

def PartialSurjection (lam a f : ZFSet.{u}) : Prop :=
  f ⊆ ZFSet.prod lam a ∧
  (∀ i y z, ZFSet.pair i y ∈ f → ZFSet.pair i z ∈ f → y = z) ∧
  ∀ y ∈ a, ∃ i ∈ lam, ZFSet.pair i y ∈ f

/-- The actual graph's pairs are precisely the selected ordinal-indexed
entries, and it is single-valued with full range. -/
theorem enumerated_graph (M : ZFSet.{u}) (hM : M.IsTransitive) (lam : ZFSet.{u})
    (hLamM : lam ∈ M) (top : P) (G : Set P) (htop : top ∈ G)
    (check : M → N) (hc : CheckCodes A M top check) (a f : N)
    (ρ : lam → N) (p : lam → P) (o : lam → N)
    (he : Enumerates A a lam ρ p)
    (ho : ∀ i : lam, OrderedCode A top (check ⟨i.1,hM.mem_trans i.2 hLamM⟩) (ρ i) (o i))
    (hf : A.children f = GraphChildren lam o p) :
    (∀ z, z ∈ value A G f ↔ ∃ i : lam, p i ∈ G ∧ z = ZFSet.pair i.1 (value A G (ρ i))) ∧
    PartialSurjection lam (value A G a) (value A G f) := by
  have hop (i : lam) : value A G (o i) = ZFSet.pair i.1 (value A G (ρ i)) := by
    rw [ordered_value A G top htop _ _ _ (ho i),check_value A M hM top G htop check hc]
  have hgraph (z) : z ∈ value A G f ↔ ∃ i : lam, p i ∈ G ∧ z = ZFSet.pair i.1 (value A G (ρ i)) := by
    rw [mem_value]
    constructor
    · rintro ⟨τ,r,hτ,hr,hz⟩
      rw [hf] at hτ
      obtain ⟨i,hi⟩ := hτ
      cases hi
      exact ⟨i,hr,hz.symm.trans (hop i)⟩
    · rintro ⟨i,hi,hz⟩
      exact ⟨o i,p i,by rw [hf]; exact ⟨i,rfl⟩,hi,(hop i).trans hz.symm⟩
  have ha (y) : y ∈ value A G a ↔ ∃ i : lam, p i ∈ G ∧ value A G (ρ i) = y := by
    rw [mem_value]
    constructor
    · rintro ⟨τ,r,hτ,hr,hy⟩
      rw [he] at hτ
      obtain ⟨i,hi⟩ := hτ
      cases hi
      exact ⟨i,hr,hy⟩
    · rintro ⟨i,hi,hy⟩
      exact ⟨ρ i,p i,by rw [he]; exact ⟨i,rfl⟩,hi,hy⟩
  refine ⟨hgraph,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (hgraph z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨i.2,(ha _).mpr ⟨i,hi,rfl⟩⟩
  · intro i y z hy hz
    obtain ⟨iy,_,hy⟩ := (hgraph _).mp hy
    obtain ⟨iz,_,hz⟩ := (hgraph _).mp hz
    obtain ⟨hiy,hy⟩ := ZFSet.pair_inj.mp hy
    obtain ⟨hiz,hz⟩ := ZFSet.pair_inj.mp hz
    have heq : iy = iz := Subtype.ext (hiy.symm.trans hiz)
    rw [heq] at hy
    exact hy.trans hz.symm
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := (ha y).mp hy
    exact ⟨i.1,i.2,(hgraph _).mpr ⟨i,hi,rfl⟩⟩

/-- The actual domain of the selected graph, a true subset of the ordinal. -/
noncomputable def Domain (lam a f : ZFSet.{u}) : ZFSet.{u} :=
  lam.sep (fun i => ∃ y ∈ a, ZFSet.pair i y ∈ f)

theorem partial_function (lam a f : ZFSet.{u}) (h : PartialSurjection lam a f) :
    (Domain lam a f ⊆ lam) ∧ ZFSet.IsFunc (Domain lam a f) a f ∧
      (∀ y ∈ a, ∃ i ∈ Domain lam a f, ZFSet.pair i y ∈ f) := by
  refine ⟨fun i hi => (ZFSet.mem_sep.mp hi).1,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := ZFSet.mem_prod.mp (h.1 hz)
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_sep.mpr ⟨hi,y,hy,hz⟩,hy⟩
  · intro i hi
    obtain ⟨_,y,_,hy⟩ := ZFSet.mem_sep.mp hi
    exact ⟨y,hy,fun z hz => h.2.1 i z y hz hy⟩
  · intro y hy
    obtain ⟨i,hi,hiy⟩ := h.2.2 y hy
    exact ⟨i,ZFSet.mem_sep.mpr ⟨hi,y,hy,hiy⟩,hiy⟩

/-- The precise minimum-index relation in the actual ordered-pair graph. -/
def Minimum (f i y : ZFSet.{u}) : Prop :=
  ZFSet.pair i y ∈ f ∧ ∀ j ∈ i, ZFSet.pair j y ∉ f

theorem minimum_unique (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal)
    (h : PartialSurjection lam a f) (y : ZFSet.{u}) (hy : y ∈ a) :
    ∃! i, i ∈ lam ∧ Minimum f i y := by
  obtain ⟨i,hi,hiy⟩ := h.2.2 y hy
  let s : Set ZFSet.{u} := {j | j ∈ lam ∧ ZFSet.pair j y ∈ f}
  obtain ⟨m,hm,hmin⟩ := ZFSet.mem_wf.has_min s ⟨i,hi,hiy⟩
  have hM : Minimum f m y := ⟨hm.2,fun j hj hjy => hmin j ⟨hLam.mem_trans hj hm.1,hjy⟩ hj⟩
  refine ⟨m,⟨hm.1,hM⟩,?_⟩
  intro k hk
  rcases ZFSet.IsOrdinal.mem_trichotomous (hLam.mem hk.1) (hLam.mem hm.1) with hkm|he|hmk
  · exact (hM.2 k hkm hk.2.1).elim
  · exact he
  · exact (hk.2.2 m hmk hM.1).elim

/-- The true external first-index function into the old ordinal. -/
noncomputable def firstIndex (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal)
    (h : PartialSurjection lam a f) (x : a) : lam :=
  ⟨Classical.choose (minimum_unique lam a f hLam h x.1 x.2).exists,
    (Classical.choose_spec (minimum_unique lam a f hLam h x.1 x.2).exists).1⟩

theorem firstIndex_spec (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal)
    (h : PartialSurjection lam a f) (x : a) : Minimum f (firstIndex lam a f hLam h x).1 x.1 :=
  (Classical.choose_spec (minimum_unique lam a f hLam h x.1 x.2).exists).2

theorem firstIndex_injective (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal)
    (h : PartialSurjection lam a f) : Function.Injective (firstIndex lam a f hLam h) := by
  intro x y he
  apply Subtype.ext
  have hx := (firstIndex_spec lam a f hLam h x).1
  have hy := (firstIndex_spec lam a f hLam h y).1
  rw [he] at hx
  exact h.2.1 _ _ _ hx hy

/-- Actual set graph of each element's earliest index, in Kuratowski form. -/
noncomputable def EarliestGraph (lam a f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun y i => Minimum f i y) a lam

theorem earliest_graph (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal)
    (h : PartialSurjection lam a f) :
    ZFSet.IsFunc a lam (EarliestGraph lam a f) ∧
    ∀ y i : ZFSet.{u}, ZFSet.pair y i ∈ EarliestGraph lam a f ↔
      y ∈ a ∧ i ∈ lam ∧ Minimum f i y := by
  have hgraph (y i : ZFSet.{u}) : ZFSet.pair y i ∈ EarliestGraph lam a f ↔
      y ∈ a ∧ i ∈ lam ∧ Minimum f i y := by
    rw [EarliestGraph,ZFSet.mem_pairSep]
    constructor
    · rintro ⟨y',hy',i',hi',he,hm⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hy',hi',hm⟩
    · rintro ⟨hy,hi,hm⟩
      exact ⟨y,hy,i,hi,rfl,hm⟩
  refine ⟨⟨?_,?_⟩,hgraph⟩
  · intro z hz
    obtain ⟨y,hy,i,hi,rfl,_⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hy,hi⟩
  · intro y hy
    obtain ⟨i,hi,huniq⟩ := minimum_unique lam a f hLam h y hy
    exact ⟨i,(hgraph y i).mpr ⟨hy,hi⟩,fun j hj => huniq j ((hgraph y j).mp hj).2⟩

/-- Actual set relation pulling the ordinal order back through the unique
minimum index (not through an arbitrary representative). -/
noncomputable def OrderGraph (lam a f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun x y => ∃ i ∈ lam, ∃ j ∈ lam,
    Minimum f i x ∧ Minimum f j y ∧ i ∈ j) a a

theorem order_graph (lam a f : ZFSet.{u}) (hLam : lam.IsOrdinal) (h : PartialSurjection lam a f) :
    (∀ x y : a, ZFSet.pair x.1 y.1 ∈ OrderGraph lam a f ↔
      (firstIndex lam a f hLam h x).1 ∈ (firstIndex lam a f hLam h y).1) ∧
      IsWellOrder a (fun x y => ZFSet.pair x.1 y.1 ∈ OrderGraph lam a f) := by
  have hfirst (x : a) (i : ZFSet.{u}) (hi : i ∈ lam) (hm : Minimum f i x.1) :
      i = (firstIndex lam a f hLam h x).1 := by
    obtain ⟨j,_,hj⟩ := minimum_unique lam a f hLam h x.1 x.2
    exact (hj i ⟨hi,hm⟩).trans (hj _ ⟨(firstIndex lam a f hLam h x).2,firstIndex_spec lam a f hLam h x⟩).symm
  have he (x y : a) : ZFSet.pair x.1 y.1 ∈ OrderGraph lam a f ↔
      (firstIndex lam a f hLam h x).1 ∈ (firstIndex lam a f hLam h y).1 := by
    rw [OrderGraph,ZFSet.mem_pairSep]
    constructor
    · rintro ⟨x',hx,y',hy,he,i,hi,j,hj,hix,hjy,hij⟩
      obtain ⟨hx',hy'⟩ := ZFSet.pair_inj.mp he
      rw [← hx'] at hix
      rw [← hy'] at hjy
      rw [hfirst x i hi hix,hfirst y j hj hjy] at hij
      exact hij
    · intro hxy
      exact ⟨x.1,x.2,y.1,y.2,rfl,_,(firstIndex lam a f hLam h x).2,_,
        (firstIndex lam a f hLam h y).2,firstIndex_spec lam a f hLam h x,
        firstIndex_spec lam a f hLam h y,hxy⟩
  refine ⟨he,?_⟩
  have hr : (fun x y : a => ZFSet.pair x.1 y.1 ∈ OrderGraph lam a f) =
      (fun x y : a => (firstIndex lam a f hLam h x).1 ∈ (firstIndex lam a f hLam h y).1) :=
    funext fun x => funext fun y => propext (he x y)
  rw [hr]
  refine { wf := InvImage.wf (fun x : a => (firstIndex lam a f hLam h x).1) ZFSet.mem_wf,
           trichotomous := ?_ }
  intro x y hxy hyx
  apply firstIndex_injective lam a f hLam h
  apply Subtype.ext
  rcases ZFSet.IsOrdinal.mem_trichotomous (hLam.mem (firstIndex lam a f hLam h x).2)
    (hLam.mem (firstIndex lam a f hLam h y).2) with h|h|h
  · exact (hxy h).elim
  · exact h
  · exact (hyx h).elim

/-- Math Workspace anchor: h-589abd784c54e668

The external proof component of source 24.4. The exact source graph
name exists under the local old code assumptions; the first-index and
wellorder graphs are proved to be genuine external sets, not claimed to
belong to the extension without the missing internal closure argument. -/
theorem enumerated_name_wellorder (M : ZFSet.{u}) (hM : M.IsTransitive)
    (lam : ZFSet.{u}) (hLamM : lam ∈ M) (hLam : lam.IsOrdinal) (top : P)
    (G : Set P) (htop : top ∈ G) (check : M → N) (hc : CheckCodes A M top check)
    (a f : N) (ρ : lam → N) (p : lam → P) (o : lam → N)
    (he : Enumerates A a lam ρ p)
    (ho : ∀ i : lam, OrderedCode A top (check ⟨i.1,hM.mem_trans i.2 hLamM⟩) (ρ i) (o i))
    (hf : A.children f = GraphChildren lam o p) :
    (∀ z, z ∈ value A G f ↔ ∃ i : lam, p i ∈ G ∧ z = ZFSet.pair i.1 (value A G (ρ i))) ∧
    value A G f ∈ Extension A G ∧
    Domain lam (value A G a) (value A G f) ⊆ lam ∧
    ZFSet.IsFunc (Domain lam (value A G a) (value A G f)) (value A G a) (value A G f) ∧
    (∀ y ∈ value A G a, ∃ i ∈ Domain lam (value A G a) (value A G f), ZFSet.pair i y ∈ value A G f) ∧
    (∀ y ∈ value A G a, ∃! i, i ∈ lam ∧ Minimum (value A G f) i y) ∧
    ZFSet.IsFunc (value A G a) lam (EarliestGraph lam (value A G a) (value A G f)) ∧
    (∀ y z i, ZFSet.pair y i ∈ EarliestGraph lam (value A G a) (value A G f) →
      ZFSet.pair z i ∈ EarliestGraph lam (value A G a) (value A G f) → y = z) ∧
    IsWellOrder (value A G a) (fun x y => ZFSet.pair x.1 y.1 ∈
      OrderGraph lam (value A G a) (value A G f)) := by
  obtain ⟨hg,hS⟩ := enumerated_graph A M hM lam hLamM top G htop check hc a f ρ p o he ho hf
  obtain ⟨hd,hF,hsur⟩ := partial_function lam _ _ hS
  obtain ⟨hE,heE⟩ := earliest_graph lam _ _ hLam hS
  refine ⟨hg,ZFSet.mem_range_self (f := value A G) f,hd,hF,hsur,minimum_unique lam _ _ hLam hS,hE,?_,
    (order_graph lam _ _ hLam hS).2⟩
  intro y z i hy hz
  exact hS.2.1 i y z ((heE y i).mp hy).2.2.1 ((heE z i).mp hz).2.2.1

end MathLibrary.Logic.ForcingWellorder
