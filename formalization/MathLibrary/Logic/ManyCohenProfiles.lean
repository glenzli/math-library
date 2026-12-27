import MathLibrary.Logic.DeltaSystems
import MathLibrary.Logic.FiniteFunctionCollapse

namespace MathLibrary.Logic.ManyCohenProfiles

open Set ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth (Extension)
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
open MathLibrary.Logic.FiniteFunctionCollapse (NatSet natSet_injective mem_omega_iff)
open MathLibrary.Logic.DeltaSystems (Condition Stronger CCC cohen_ccc)
open scoped Classical
universe u
variable {I : Type u}

/-- Exactly the previously verified finite Boolean graph conditions at
I × ℕ, using the same reversed-inclusion forcing order. -/
local instance conditionOrder : PartialOrder (Condition (I × ℕ)) where
  le := Stronger
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Finset.Subset.antisymm h₂ h₁)

def empty : Condition (I × ℕ) := ⟨∅,by simp⟩
theorem le_empty (p : Condition (I × ℕ)) : p ≤ empty := Finset.empty_subset _

def Holds (p : Condition (I × ℕ)) (i : I) (n : ℕ) (b : Bool) : Prop :=
  ((i,n),b) ∈ p.1

private theorem holds_unique {p : Condition (I × ℕ)} {i : I} {n : ℕ} {b d : Bool}
    (hb : Holds p i n b) (hd : Holds p i n d) : b = d :=
  p.2 (i,n) b d hb hd

private theorem fresh_at_both (p : Condition (I × ℕ)) (i j : I) :
    ∃ n : ℕ, (∀ b, ¬ Holds p i n b) ∧ ∀ b, ¬ Holds p j n b := by
  classical
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (p.1.image (fun e => e.1.2))
  refine ⟨n,?_ ,?_⟩
  · intro b hb
    exact hn (Finset.mem_image.mpr ⟨((i,n),b),hb,rfl⟩)
  · intro b hb
    exact hn (Finset.mem_image.mpr ⟨((j,n),b),hb,rfl⟩)

/-- Extend a condition at an actually fresh coordinate, retaining its
entire previous graph. -/
noncomputable def insertFresh (p : Condition (I × ℕ)) (i : I) (n : ℕ) (b : Bool)
    (h : ∀ d, ¬ Holds p i n d) : Condition (I × ℕ) :=
  ⟨insert ((i,n),b) p.1,by
    intro x a c ha hc
    rcases Finset.mem_insert.mp ha with ha|ha
    · rcases Finset.mem_insert.mp hc with hc|hc
      · exact congrArg Prod.snd (ha.trans hc.symm)
      · have hx := congrArg Prod.fst ha
        change x = (i,n) at hx
        rw [hx] at hc
        exact (h c hc).elim
    · rcases Finset.mem_insert.mp hc with hc|hc
      · have hx := congrArg Prod.fst hc
        change x = (i,n) at hx
        rw [hx] at ha
        exact (h a ha).elim
      · exact p.2 x a c ha hc⟩

private theorem insert_le (p : Condition (I × ℕ)) (i : I) (n : ℕ) (b : Bool)
    (h : ∀ d, ¬ Holds p i n d) : insertFresh p i n b h ≤ p :=
  fun _ he => Finset.mem_insert_of_mem he

private theorem insert_holds (p : Condition (I × ℕ)) (i : I) (n : ℕ) (b : Bool)
    (h : ∀ d, ¬ Holds p i n d) : Holds (insertFresh p i n b h) i n b :=
  Finset.mem_insert_self _ _

def Coordinate (i : I) (n : ℕ) : Set (Condition (I × ℕ)) := {p | ∃ b, Holds p i n b}
def Difference (i j : I) : Set (Condition (I × ℕ)) :=
  {p | ∃ n, Holds p i n false ∧ Holds p j n true}

theorem coordinate_dense (i : I) (n : ℕ) : Dense (Coordinate i n) := by
  intro p
  by_cases h : ∃ b, Holds p i n b
  · exact ⟨p,h,le_rfl⟩
  · push Not at h
    exact ⟨insertFresh p i n false h,⟨false,insert_holds p i n false h⟩,insert_le p i n false h⟩

/-- The real two-profile disagreement requirement is dense, by writing
opposite bits at a simultaneously fresh natural coordinate. -/
theorem difference_dense {i j : I} (hij : i ≠ j) : Dense (Difference i j) := by
  intro p
  obtain ⟨n,hi,hj⟩ := fresh_at_both p i j
  let q := insertFresh p i n false hi
  have hqfresh (b : Bool) : ¬ Holds q j n b := by
    intro h
    rcases Finset.mem_insert.mp h with he|he
    · exact hij (congrArg (fun e => e.1.1) he).symm
    · exact hj b he
  let r := insertFresh q j n true hqfresh
  have hrq : r ≤ q := insert_le q j n true hqfresh
  have hqp : q ≤ p := insert_le p i n false hi
  exact ⟨r,⟨n,hrq (insert_holds p i n false hi),insert_holds q j n true hqfresh⟩,hrq.trans hqp⟩

def IsUnion (G : Set (Condition (I × ℕ))) (F : I → ℕ → Bool) : Prop :=
  ∀ i n b, F i n = b ↔ ∃ p ∈ G, Holds p i n b

private theorem witnessed (𝒟 : Set (Set (Condition (I × ℕ)))) (G : Set (Condition (I × ℕ)))
    (hC : ∀ i n, Coordinate i n ∈ 𝒟) (hG : Generic 𝒟 G) (i : I) (n : ℕ) :
    ∃ b, ∃ p ∈ G, Holds p i n b := by
  obtain ⟨p,hp,b,hb⟩ := hG.2 (Coordinate i n) (hC i n) (coordinate_dense i n)
  exact ⟨b,p,hp,hb⟩

/-- Real total union and pairwise distinct profiles of an actual generic. -/
theorem generic_profiles (𝒟 : Set (Set (Condition (I × ℕ)))) (G : Set (Condition (I × ℕ)))
    (hC : ∀ i n, Coordinate i n ∈ 𝒟)
    (hD : ∀ i j, i ≠ j → Difference i j ∈ 𝒟) (hG : Generic 𝒟 G) :
    ∃! F : I → ℕ → Bool, IsUnion G F ∧ Function.Injective F := by
  let F (i : I) (n : ℕ) := Classical.choose (witnessed 𝒟 G hC hG i n)
  have hF (i : I) (n : ℕ) : ∃ p ∈ G, Holds p i n (F i n) :=
    Classical.choose_spec (witnessed 𝒟 G hC hG i n)
  have hu : IsUnion G F := by
    intro i n b
    constructor
    · intro he
      rw [← he]
      exact hF i n
    · rintro ⟨p,hp,hb⟩
      obtain ⟨q,hq,hc⟩ := hF i n
      obtain ⟨r,_,hrp,hrq⟩ := hG.1.directed hp hq
      exact holds_unique (hrq hc) (hrp hb)
  refine ⟨F,⟨hu,?_⟩,?_⟩
  · intro i j he
    by_contra hij
    obtain ⟨p,hp,n,hi,hj⟩ := hG.2 (Difference i j) (hD i j hij) (difference_dense hij)
    have hfi := (hu i n false).mpr ⟨p,hp,hi⟩
    have hfj := (hu j n true).mpr ⟨p,hp,hj⟩
    rw [he,hfj] at hfi
    exact Bool.noConfusion hfi
  · intro D hD
    funext i n
    exact (hD.1 i n (F i n)).mpr ((hu i n (F i n)).mp rfl)

/-- Actual set-of-natural-number profile, with exact membership. -/
noncomputable def ProfileSet (F : I → ℕ → Bool) (i : I) : ZFSet.{u} :=
  ZFSet.omega.sep (fun x => ∃ n, NatSet n = x ∧ F i n = true)

theorem profile_mem (F : I → ℕ → Bool) (i : I) (n : ℕ) :
    NatSet.{u} n ∈ ProfileSet F i ↔ F i n = true := by
  rw [ProfileSet,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,m,he,hm⟩
    exact (natSet_injective he) ▸ hm
  · intro h
    exact ⟨(mem_omega_iff _).mpr ⟨n,rfl⟩,n,rfl,h⟩

theorem profile_injective (F : I → ℕ → Bool) (hF : Function.Injective F) :
    Function.Injective (ProfileSet F) := by
  intro i j he
  apply hF
  funext n
  have h : F i n = true ↔ F j n = true :=
    calc
      F i n = true ↔ NatSet.{u} n ∈ ProfileSet F i := (profile_mem F i n).symm
      _ ↔ NatSet.{u} n ∈ ProfileSet F j := by rw [he]
      _ ↔ F j n = true := profile_mem F j n
  cases hi : F i n <;> cases hj : F j n <;> simp_all

theorem profile_subset (F : I → ℕ → Bool) (i : I) : ProfileSet F i ⊆ ZFSet.omega :=
  fun _ h => (ZFSet.mem_sep.mp h).1

/-- Actual Boolean values as the two distinct true von Neumann numerals. -/
noncomputable def BitSet (b : Bool) : ZFSet.{u} := NatSet (if b then 1 else 0)
noncomputable def Bits : ZFSet.{u} := {BitSet false,BitSet true}

theorem bitSet_injective : Function.Injective (BitSet.{u}) := by
  intro b c h
  have he := natSet_injective h
  cases b <;> cases c <;> simp_all [BitSet]

theorem bitSet_mem (b : Bool) : BitSet.{u} b ∈ Bits := by
  cases b <;> simp [Bits]

variable {N : Type u} {M idx : ZFSet.{u}}

/-- Real old Kuratowski pair of the index-coordinate pair and its bit. -/
noncomputable def GraphEntry (e : I ≃ ↥idx) (i : I) (n : ℕ) (b : Bool) : ZFSet.{u} :=
  ZFSet.pair (ZFSet.pair (e i).1 (NatSet n)) (BitSet b)

/-- The exact source check-name graph, with the condition attached to
every actual assignment it contains. -/
def GraphChildren (e : I ≃ ↥idx) (hEntries : ∀ i n b, GraphEntry e i n b ∈ M)
    (check : M → N) : Set (N × Condition (I × ℕ)) :=
  {pr | ∃ i n b, Holds pr.2 i n b ∧ pr.1 = check ⟨GraphEntry e i n b,hEntries i n b⟩}

theorem graph_value (A : Names N (Condition (I × ℕ))) (hM : M.IsTransitive)
    (e : I ≃ ↥idx) (hEntries : ∀ i n b, GraphEntry e i n b ∈ M)
    (G : Set (Condition (I × ℕ))) (hG : IsFilter G) (check : M → N)
    (hc : CheckCodes A M empty check) (f : N) (hf : A.children f = GraphChildren e hEntries check) :
    ∀ z, z ∈ value A G f ↔ ∃ i n b, z = GraphEntry e i n b ∧ ∃ p ∈ G, Holds p i n b := by
  obtain ⟨p,hp⟩ := hG.nonempty
  have ht := hG.weakClosed hp (le_empty p)
  have hcheck (i : I) (n : ℕ) (b : Bool) : value A G (check ⟨_,hEntries i n b⟩) =
      GraphEntry e i n b := check_value A M hM empty G ht check hc _
  intro z
  rw [mem_value]
  constructor
  · rintro ⟨τ,p,hτ,hp,hz⟩
    rw [hf] at hτ
    obtain ⟨i,n,b,hb,he⟩ := hτ
    change τ = _ at he
    rw [he,hcheck] at hz
    exact ⟨i,n,b,hz.symm,p,hp,hb⟩
  · rintro ⟨i,n,b,hz,p,hp,hb⟩
    exact ⟨check ⟨_,hEntries i n b⟩,p,by rw [hf]; exact ⟨i,n,b,hb,rfl⟩,hp,
      (hcheck i n b).trans hz.symm⟩

theorem graph_function (A : Names N (Condition (I × ℕ))) (hM : M.IsTransitive)
    (e : I ≃ ↥idx) (hEntries : ∀ i n b, GraphEntry e i n b ∈ M)
    (G : Set (Condition (I × ℕ))) (hG : IsFilter G) (check : M → N)
    (hc : CheckCodes A M empty check) (f : N) (hf : A.children f = GraphChildren e hEntries check)
    (F : I → ℕ → Bool) (hu : IsUnion G F) :
    (∀ z, z ∈ value A G f ↔ ∃ i n, z = GraphEntry e i n (F i n)) ∧
      ZFSet.IsFunc (ZFSet.prod idx ZFSet.omega) Bits (value A G f) := by
  have h := graph_value A hM e hEntries G hG check hc f hf
  have hh (z) : z ∈ value A G f ↔ ∃ i n, z = GraphEntry e i n (F i n) := by
    constructor
    · intro hz
      obtain ⟨i,n,b,he,p,hp,hb⟩ := (h z).mp hz
      rw [← (hu i n b).mpr ⟨p,hp,hb⟩] at he
      exact ⟨i,n,he⟩
    · rintro ⟨i,n,rfl⟩
      obtain ⟨p,hp,hb⟩ := (hu i n (F i n)).mp rfl
      exact (h _).mpr ⟨i,n,F i n,rfl,p,hp,hb⟩
  refine ⟨hh,⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨i,n,rfl⟩ := (hh z).mp hz
    apply ZFSet.pair_mem_prod.mpr
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨(e i).2,(mem_omega_iff _).mpr ⟨n,rfl⟩⟩,bitSet_mem _⟩
  · intro x hx
    obtain ⟨a,ha,m,hm,rfl⟩ := ZFSet.mem_prod.mp hx
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    obtain ⟨n,rfl⟩ := (mem_omega_iff m).mp hm
    have he : (e i).1 = a := congrArg Subtype.val hi
    refine ⟨BitSet (F i n),(hh _).mpr ⟨i,n,by simp [GraphEntry,he]⟩,?_⟩
    intro y hy
    obtain ⟨j,k,hj⟩ := (hh _).mp hy
    obtain ⟨hpair,hy⟩ := ZFSet.pair_inj.mp hj
    obtain ⟨hij,hnk⟩ := ZFSet.pair_inj.mp hpair
    have hi' : i = j := e.injective (Subtype.ext (he.trans hij))
    rw [← hi',← natSet_injective hnk] at hy
    exact hy

/-- Math Workspace anchor: h-7fdcc6e46cab0b54

Source 25.5 proof component: actual generic union and distinct profile
subsets, plus the exact real graph name. The whole internal index-to-profile
map and cardinal preservation are not asserted from this external proof. -/
theorem many_cohen_profiles (A : Names N (Condition (I × ℕ))) (hM : M.IsTransitive)
    (hIdx : idx ∈ M) (hOmega : ZFSet.omega ∈ M)
    (hDom : ZFSet.prod idx ZFSet.omega ∈ M) (hBits : Bits ∈ M)
    (e : I ≃ ↥idx) (hEntries : ∀ i n b, GraphEntry e i n b ∈ M)
    (𝒟 : Set (Set (Condition (I × ℕ)))) (G : Set (Condition (I × ℕ)))
    (hC : ∀ i n, Coordinate i n ∈ 𝒟)
    (hD : ∀ i j, i ≠ j → Difference i j ∈ 𝒟) (hG : Generic 𝒟 G)
    (check : M → N) (hc : CheckCodes A M empty check) (f : N)
    (hf : A.children f = GraphChildren e hEntries check) :
    CCC (I × ℕ) ∧ (∀ (i : I) n, Dense (Coordinate i n)) ∧ (∀ i j : I, i ≠ j → Dense (Difference i j)) ∧
    (∃! F : I → ℕ → Bool, IsUnion G F ∧ Function.Injective F) ∧
    (∀ F, IsUnion G F → Function.Injective F →
      Function.Injective (ProfileSet F) ∧ (∀ i, ProfileSet F i ∈ ZFSet.omega.powerset) ∧
      (∀ z, z ∈ value A G f ↔ ∃ i n, z = GraphEntry e i n (F i n))) ∧
    ZFSet.IsFunc (ZFSet.prod idx ZFSet.omega) Bits (value A G f) ∧
    value A G f ∈ Extension A G ∧ idx ∈ Extension A G ∧ ZFSet.omega ∈ Extension A G ∧
    ZFSet.prod idx ZFSet.omega ∈ Extension A G ∧ Bits ∈ Extension A G := by
  have hU := generic_profiles 𝒟 G hC hD hG
  obtain ⟨F,hF⟩ := hU.exists
  have hFun := (graph_function A hM e hEntries G hG.1 check hc f hf F hF.1).2
  obtain ⟨p,hp⟩ := hG.1.nonempty
  have ht := hG.1.weakClosed hp (le_empty p)
  have old_mem (x : ZFSet.{u}) (hx : x ∈ M) : x ∈ Extension A G :=
    ZFSet.mem_range.mpr ⟨check ⟨x,hx⟩,check_value A M hM empty G ht check hc _⟩
  refine ⟨cohen_ccc _,coordinate_dense,fun _ _ h => difference_dense h,hU,?_,hFun,
    ZFSet.mem_range_self (f := value A G) f,old_mem _ hIdx,old_mem _ hOmega,old_mem _ hDom,old_mem _ hBits⟩
  intro F hu hi
  exact ⟨profile_injective F hi,fun i => ZFSet.mem_powerset.mpr (profile_subset F i),
    (graph_function A hM e hEntries G hG.1 check hc f hf F hu).1⟩

end MathLibrary.Logic.ManyCohenProfiles
