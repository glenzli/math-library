import MathLibrary.Logic.CountablePartialFunctions
import MathLibrary.Logic.ForcingWellorder

namespace MathLibrary.Logic.OldRealEnumeration

open Set ZFSet Ordinal
open MathLibrary.Logic.AtomicForcingTruth (Names value mem_value)
open MathLibrary.Logic.FullForcingTruth (Extension)
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
open MathLibrary.Logic.CountablePartialFunctions
  (Condition Stronger InsertClosed Fresh Coordinate RangeValue GenericOn IsFilterOn IsUnion
    countable_partial_function_construction)
open MathLibrary.Logic.ForcingWellorder (PartialSurjection Minimum EarliestGraph minimum_unique earliest_graph)
universe u
variable {I X N : Type u}
variable {δ R M : ZFSet.{u}}

/-- The actual two-element set of von Neumann numerals. -/
def Two : ZFSet.{u} := {∅,{∅}}

/-- Actual binary real graph, not merely an external sequence index. -/
def OldBinaryReal (M x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ ZFSet.IsFunc ZFSet.omega Two x

/-- Empty graph is the genuine weakest permitted condition. -/
def empty : Condition I X where
  graph := ∅
  single := by simp
  countable := by simp

theorem stronger_empty (p : Condition I X) : Stronger p empty := Set.empty_subset _

/-- Exact source name for the union graph: check-name of the real old
Kuratowski pair, labelled by a permitted old condition containing that entry. -/
def GraphChildren (P : Set (Condition I X)) (eI : I ≃ ↥δ) (eX : X ≃ ↥R)
    (hpairs : ∀ i x, ZFSet.pair (eI i).1 (eX x).1 ∈ M) (check : M → N) :
    Set (N × Condition I X) :=
  {pr | pr.2 ∈ P ∧ ∃ i x, (i,x) ∈ pr.2.graph ∧
    pr.1 = check ⟨ZFSet.pair (eI i).1 (eX x).1,hpairs i x⟩}

/-- The explicit graph name's real value is exactly the union of actual
selected permitted condition graphs, without postulating its value. -/
theorem graph_value (A : Names N (Condition I X)) (hM : M.IsTransitive)
    (P : Set (Condition I X)) (hEmpty : empty ∈ P) (eI : I ≃ ↥δ) (eX : X ≃ ↥R)
    (hpairs : ∀ i x, ZFSet.pair (eI i).1 (eX x).1 ∈ M)
    (G : Set (Condition I X)) (hG : IsFilterOn P G)
    (check : M → N) (hc : CheckCodes A M empty check)
    (f : N) (hf : A.children f = GraphChildren P eI eX hpairs check) :
    ∀ z, z ∈ value A G f ↔
      ∃ i x, z = ZFSet.pair (eI i).1 (eX x).1 ∧ ∃ p ∈ G, (i,x) ∈ p.graph := by
  obtain ⟨p,hp⟩ := hG.nonempty
  have ht : empty ∈ G := hG.weakClosed hEmpty hp (stronger_empty p)
  have hcheck (i : I) (x : X) : value A G (check ⟨_,hpairs i x⟩) =
      ZFSet.pair (eI i).1 (eX x).1 :=
    check_value A M hM empty G ht check hc _
  intro z
  rw [mem_value]
  constructor
  · rintro ⟨ρ,p,hρ,hp,hz⟩
    rw [hf] at hρ
    obtain ⟨_,i,x,hix,he⟩ := hρ
    change ρ = _ at he
    rw [he,hcheck] at hz
    exact ⟨i,x,hz.symm,p,hp,hix⟩
  · rintro ⟨i,x,hz,p,hp,hix⟩
    exact ⟨check ⟨_,hpairs i x⟩,p,by rw [hf]; exact ⟨hG.allowed hp,i,x,hix,rfl⟩,
      hp,(hcheck i x).trans hz.symm⟩

/-- The true function graph is a set-theoretic single-valued surjection
from the old ordinal to the entire old real set. -/
theorem graph_function (A : Names N (Condition I X)) (hM : M.IsTransitive)
    (P : Set (Condition I X)) (hEmpty : empty ∈ P) (eI : I ≃ ↥δ) (eX : X ≃ ↥R)
    (hpairs : ∀ i x, ZFSet.pair (eI i).1 (eX x).1 ∈ M)
    (G : Set (Condition I X)) (hG : IsFilterOn P G)
    (check : M → N) (hc : CheckCodes A M empty check)
    (f : N) (hf : A.children f = GraphChildren P eI eX hpairs check)
    (F : I → X) (hU : IsUnion G F) (hSur : Function.Surjective F) :
    (∀ z, z ∈ value A G f ↔ ∃ i, z = ZFSet.pair (eI i).1 (eX (F i)).1) ∧
      ZFSet.IsFunc δ R (value A G f) ∧ PartialSurjection δ R (value A G f) := by
  have hg := graph_value A hM P hEmpty eI eX hpairs G hG check hc f hf
  have hh (z) : z ∈ value A G f ↔ ∃ i, z = ZFSet.pair (eI i).1 (eX (F i)).1 := by
    constructor
    · intro hz
      obtain ⟨i,x,he,p,hp,hix⟩ := (hg z).mp hz
      rw [← (hU i x).mpr ⟨p,hp,hix⟩] at he
      exact ⟨i,he⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨p,hp,hix⟩ := (hU i (F i)).mp rfl
      exact (hg _).mpr ⟨i,F i,rfl,p,hp,hix⟩
  have hsub : value A G f ⊆ ZFSet.prod δ R := by
    intro z hz
    obtain ⟨i,rfl⟩ := (hh z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨(eI i).2,(eX (F i)).2⟩
  have hsingle (a y z : ZFSet.{u}) (hy : ZFSet.pair a y ∈ value A G f)
      (hz : ZFSet.pair a z ∈ value A G f) : y = z := by
    obtain ⟨i,hi⟩ := (hh _).mp hy
    obtain ⟨j,hj⟩ := (hh _).mp hz
    obtain ⟨hia,hiy⟩ := ZFSet.pair_inj.mp hi
    obtain ⟨hja,hjz⟩ := ZFSet.pair_inj.mp hj
    have heq : i = j := eI.injective (Subtype.ext (hia.symm.trans hja))
    rw [heq] at hiy
    exact hiy.trans hjz.symm
  have htotal (a : ZFSet.{u}) (ha : a ∈ δ) : ∃! y, ZFSet.pair a y ∈ value A G f := by
    obtain ⟨i,hi⟩ := eI.surjective ⟨a,ha⟩
    have ha' : (eI i).1 = a := congrArg Subtype.val hi
    have hg : ZFSet.pair a (eX (F i)).1 ∈ value A G f := (hh _).mpr ⟨i,by rw [ha']⟩
    exact ⟨(eX (F i)).1,hg,fun y hy => hsingle a y _ hy hg⟩
  have hsur' : ∀ y ∈ R, ∃ a ∈ δ, ZFSet.pair a y ∈ value A G f := by
    intro y hy
    obtain ⟨x,hx⟩ := eX.surjective ⟨y,hy⟩
    obtain ⟨i,hi⟩ := hSur x
    exact ⟨(eI i).1,(eI i).2,(hh _).mpr ⟨i,by rw [hi,hx]⟩⟩
  exact ⟨hh,⟨hsub,htotal⟩,hsub,hsingle,hsur'⟩

/-- Math Workspace anchor: h-bafd614c731c358d

Source 26.2 external old-real enumeration graph and the true earliest
index injection. The claim does not infer that the old delta is the new
omega1 or that the actual earliest index graph is in the extension. -/
theorem old_real_enumeration [Nonempty X] (A : Names N (Condition I X)) (hM : M.IsTransitive)
    (hδM : δ ∈ M) (hδ : δ.IsOrdinal) (hRM : R ∈ M) (hω : ZFSet.omega ∈ M)
    (hRealSet : ∀ y, y ∈ R ↔ OldBinaryReal M y)
    (P : Set (Condition I X)) (hEmpty : empty ∈ P) (hP : InsertClosed P) (hFresh : Fresh P)
    (eI : I ≃ ↥δ) (eX : X ≃ ↥R)
    (hpairs : ∀ i x, ZFSet.pair (eI i).1 (eX x).1 ∈ M)
    (𝒟 : Set (Set (Condition I X))) (hCoord : ∀ i, Coordinate i ∈ 𝒟)
    (hRange : ∀ x, RangeValue x ∈ 𝒟)
    (G : Set (Condition I X)) (hG : GenericOn P 𝒟 G)
    (check : M → N) (hc : CheckCodes A M empty check)
    (f : N) (hf : A.children f = GraphChildren P eI eX hpairs check) :
    (∃! F : I → X, IsUnion G F ∧ Function.Surjective F) ∧
    (∀ F, IsUnion G F → Function.Surjective F →
      (∀ z, z ∈ value A G f ↔ ∃ i, z = ZFSet.pair (eI i).1 (eX (F i)).1)) ∧
    value A G f ∈ Extension A G ∧ δ ∈ Extension A G ∧ R ∈ Extension A G ∧ ZFSet.omega ∈ Extension A G ∧
    ZFSet.IsFunc δ R (value A G f) ∧
    (∀ y, OldBinaryReal M y → ∃ a ∈ δ, ZFSet.pair a y ∈ value A G f) ∧
    (∀ y ∈ R, ∃! a, a ∈ δ ∧ Minimum (value A G f) a y) ∧
    ZFSet.IsFunc R δ (EarliestGraph δ R (value A G f)) ∧
    (∀ y z i, ZFSet.pair y i ∈ EarliestGraph δ R (value A G f) →
      ZFSet.pair z i ∈ EarliestGraph δ R (value A G f) → y = z) := by
  have hU := ((countable_partial_function_construction (I := I) (X := X)).2.2 P hP hFresh).2.2
    𝒟 hCoord hRange G hG
  obtain ⟨F,hF⟩ := hU.exists
  obtain ⟨_,hfFun,hS⟩ := graph_function A hM P hEmpty eI eX hpairs G hG.1 check hc f hf F hF.1 hF.2
  obtain ⟨hE,heE⟩ := earliest_graph δ R (value A G f) hδ hS
  obtain ⟨p,hp⟩ := hG.1.nonempty
  have ht := hG.1.weakClosed hEmpty hp (stronger_empty p)
  have old_mem (x : ZFSet.{u}) (hx : x ∈ M) : x ∈ Extension A G :=
    ZFSet.mem_range.mpr ⟨check ⟨x,hx⟩,check_value A M hM empty G ht check hc _⟩
  refine ⟨hU,?_,ZFSet.mem_range_self (f := value A G) f,old_mem _ hδM,old_mem _ hRM,old_mem _ hω,
    hfFun,?_,minimum_unique δ R (value A G f) hδ hS,hE,?_⟩
  · intro F hu hs
    exact (graph_function A hM P hEmpty eI eX hpairs G hG.1 check hc f hf F hu hs).1
  · intro y hy
    exact hS.2.2 y ((hRealSet y).mpr hy)
  · intro y z i hy hz
    exact hS.2.1 i y z ((heE y i).mp hy).2.2.1 ((heE z i).mp hz).2.2.1

end MathLibrary.Logic.OldRealEnumeration
