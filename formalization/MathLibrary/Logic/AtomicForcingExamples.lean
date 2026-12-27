import MathLibrary.Logic.CohenReal
import MathLibrary.Logic.ForcingOrdinalPreservation

namespace MathLibrary.Logic.AtomicForcingExamples

open Set Ordinal Order ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.CohenReal (Condition Holds Stronger Coordinate coordinate_dense)
open MathLibrary.Logic.ForcingOrdinalPreservation (value_rank_le CheckCodes check_value)
open MathLibrary.Logic.FullForcingTruth (Extension)
universe u

/-- Actual Cohen order, stronger finite graphs are smaller. -/
local instance cohenOrder : Preorder Condition where
  le q p := Stronger q p
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ h₁ h₂ := fun n b h => h₁ n b (h₂ n b h)

def emptyCondition : Condition := ⟨∅,fun _ => false⟩

theorem weakest (p : Condition) : p ≤ emptyCondition := by
  intro n b h
  exact False.elim (Finset.notMem_empty n h.choose)

def singleBit (b : Bool) : Condition := ⟨{0},fun _ => b⟩

private theorem singleBit_holds (b : Bool) : Holds (singleBit b) 0 b :=
  ⟨Finset.mem_singleton_self _,rfl⟩

private theorem singleBit_le_iff (p : Condition) (b : Bool) : p ≤ singleBit b ↔ Holds p 0 b := by
  constructor
  · exact fun h => h 0 b (singleBit_holds b)
  · intro hp n a h
    obtain ⟨hn,he⟩ := h
    have hn0 : n = 0 := Finset.mem_singleton.mp hn
    change b = a at he
    subst n
    subst a
    exact hp

private theorem bit_unique {p : Condition} {n : ℕ} {b b' : Bool}
    (h : Holds p n b) (h' : Holds p n b') : b = b' := by
  obtain ⟨hn,ha⟩ := h
  obtain ⟨hn',ha'⟩ := h'
  exact ha.symm.trans ha'

private theorem bit_decision (p : Condition) (n : ℕ) :
    ∃ q ≤ p, Holds q n false ∨ Holds q n true := by
  obtain ⟨q,hq,hqp⟩ := coordinate_dense n p
  refine ⟨q,hqp,?_⟩
  change n ∈ q.dom at hq
  cases h : q.value ⟨n,hq⟩
  · exact Or.inl ⟨hq,h⟩
  · exact Or.inr ⟨hq,h⟩

private def extendZero (p : Condition) (n : ℕ) : Condition :=
  ⟨insert n p.dom, fun i => if hi : i.1 ∈ p.dom then p.value ⟨i.1,hi⟩ else false⟩

private theorem extend_zero_spec (p : Condition) (n : ℕ) (h : ¬ Holds p n true) :
    extendZero p n ≤ p ∧ Holds (extendZero p n) n false := by
  constructor
  · rintro i b ⟨hi,hb⟩
    exact ⟨Finset.mem_insert_of_mem hi,by simpa [extendZero,hi] using hb⟩
  · refine ⟨Finset.mem_insert_self _ _,?_⟩
    by_cases hn : n ∈ p.dom
    · have he : p.value ⟨n,hn⟩ = false := by
        cases hb : p.value ⟨n,hn⟩
        · rfl
        · exact False.elim (h ⟨hn,hb⟩)
      simp [extendZero,hn,he]
    · simp [extendZero,hn]

/-- Labels for the genuinely recursive natural check names, the actual
Cohen name, the two-alternative singleton name, and the fixed rank-two
toggle. Constructors merely name the corresponding real child sets. -/
inductive Code where
  | checkNat : ℕ → Code
  | cohen : Code
  | dual : Code
  | toggle : Code

def children : Code → Set (Code × Condition)
  | .checkNat n => {pr | ∃ m < n, pr = (.checkNat m,emptyCondition)}
  | .cohen => {pr | ∃ n p, Holds p n true ∧ pr = (.checkNat n,p)}
  | .dual => {(.checkNat 0,singleBit false),(.checkNat 0,singleBit true)}
  | .toggle => {(.checkNat 1,singleBit true)}

noncomputable def codeRank : Code → Ordinal
  | .checkNat n => n
  | .cohen => ω
  | .dual => 1
  | .toggle => 2

noncomputable def actualNames : Names Code Condition where
  children := children
  rank := codeRank
  lower := by
    intro τ ρ r h
    cases τ with
    | checkNat n =>
        obtain ⟨m,hm,he⟩ := h
        cases he
        exact Nat.cast_lt.mpr hm
    | cohen =>
        obtain ⟨n,p,_,he⟩ := h
        cases he
        exact Ordinal.natCast_lt_omega0 n
    | dual =>
        change (ρ,r) ∈ ({(.checkNat 0,singleBit false),(.checkNat 0,singleBit true)} :
          Set (Code × Condition)) at h
        rcases (Set.mem_insert_iff.mp h) with he | he
        · cases he; exact zero_lt_one
        · have he' := Set.mem_singleton_iff.mp he
          cases he'; exact zero_lt_one
    | toggle =>
        change (ρ,r) ∈ ({(.checkNat 1,singleBit true)} : Set (Code × Condition)) at h
        have he' := Set.mem_singleton_iff.mp h
        cases he'; simp [codeRank]

private theorem empty_mem {G : Set Condition} (hG : IsFilter G) : emptyCondition ∈ G := by
  obtain ⟨p,hp⟩ := hG.nonempty
  exact hG.weakClosed hp (weakest p)

theorem check_nat_value {G : Set Condition} (hG : IsFilter G) (n : ℕ) :
    value actualNames G (.checkNat n) = (n : Ordinal).toZFSet := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨ρ,r,hρ,_,he⟩ := (mem_value actualNames G _ x).mp hx
      obtain ⟨m,hm,hp⟩ := hρ
      cases hp
      exact Ordinal.mem_toZFSet_iff.mpr ⟨m,Nat.cast_lt.mpr hm,(ih m hm).symm.trans he⟩
    · intro hx
      obtain ⟨a,ha,he⟩ := Ordinal.mem_toZFSet_iff.mp hx
      have haw : a < ω := ha.trans (Ordinal.natCast_lt_omega0 n)
      obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp haw
      subst a
      have hmn : m < n := Nat.cast_lt.mp ha
      exact (mem_value actualNames G _ x).mpr
        ⟨.checkNat m,emptyCondition,⟨m,hmn,rfl⟩,empty_mem hG,(ih m hmn).trans he⟩

theorem check_nat_self (n : ℕ) : ∀ p : Condition, ForcesEq actualNames p (.checkNat n) (.checkNat n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    apply (forcesEq_iff actualNames _ _ _).mpr
    constructor <;> apply (forcesSub_iff actualNames _ _ _).mpr <;>
      intro ρ r hr q hqp hqr
    all_goals
      obtain ⟨m,hm,he⟩ := hr
      cases he
      refine ⟨q,le_rfl,(forcesMem_iff actualNames _ _ _).mpr ?_⟩
      intro t ht
      exact ⟨t,le_rfl,.checkNat m,emptyCondition,⟨m,hm,rfl⟩,weakest t,ih m hm t⟩

theorem cohen_name_value {G : Set Condition} (hG : IsFilter G) (n : ℕ) :
    (n : Ordinal).toZFSet ∈ value actualNames G .cohen ↔ ∃ p ∈ G, Holds p n true := by
  constructor
  · intro h
    obtain ⟨ρ,r,hr,hrG,he⟩ := (mem_value actualNames G _ _).mp h
    obtain ⟨m,p,hm,hp⟩ := hr
    cases hp
    rw [check_nat_value hG m] at he
    have hm' : m = n := Nat.cast_injective (R := Ordinal)
      (by simpa only [Ordinal.rank_toZFSet] using congrArg ZFSet.rank he)
    subst m
    exact ⟨r,hrG,hm⟩
  · rintro ⟨p,hp,hpn⟩
    exact (mem_value actualNames G _ _).mpr ⟨.checkNat n,p,⟨n,p,hpn,rfl⟩,hp,check_nat_value hG n⟩

/-- The old-family generic existence and old atomic requirements explicitly
available, the actual Cohen name membership is forced exactly by writing 1.
Math Workspace anchor: h-025732de4d3e5fbd -/
theorem cohen_force_bit
    (𝒟 : Set (Set Condition)) (hOld : OldAtomicRequirements actualNames 𝒟)
    (hGeneric : ∀ q : Condition, ∃ G, Generic 𝒟 G ∧ q ∈ G)
    (n : ℕ) (p : Condition) :
    ForcesMem actualNames p (.checkNat n) .cohen ↔ Holds p n true := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨hqp,hq0⟩ := extend_zero_spec p n hn
    obtain ⟨G,hG,hqG⟩ := hGeneric (extendZero p n)
    have hpG := hG.1.weakClosed hqG hqp
    have hv := (atomic_truth actualNames 𝒟 G hG hOld (.checkNat n) .cohen).1.mpr ⟨p,hpG,h⟩
    rw [check_nat_value hG.1] at hv
    obtain ⟨r,hrG,hr1⟩ := (cohen_name_value hG.1 n).mp hv
    obtain ⟨t,_,htq,htr⟩ := hG.1.directed hqG hrG
    exact Bool.false_ne_true (bit_unique (htq n false hq0) (htr n true hr1))
  · intro h
    apply (forcesMem_iff actualNames _ _ _).mpr
    intro t ht
    exact ⟨t,le_rfl,.checkNat n,p,⟨n,p,h,rfl⟩,ht,check_nat_self n t⟩

/-- Exercise 22.2: the two actual relative density witnesses compose.
Math Workspace anchor: h-a23133002350b9ba -/
theorem atomic_membership_dense {N P : Type u} [Preorder P] (A : Names N P)
    (p : P) (τ σ : N)
    (h : DenseBelow p {q | q ≤ p ∧ ForcesMem A q τ σ}) : ForcesMem A p τ σ := by
  apply (forcesMem_iff A _ _ _).mpr
  intro r hr
  obtain ⟨q,⟨_,hq⟩,hqr⟩ := h r hr
  obtain ⟨t,ht,ρ,c,hρ,htc,he⟩ := (forcesMem_iff A _ _ _).mp hq q le_rfl
  exact ⟨t,ht.trans hqr,ρ,c,hρ,htc,he⟩

private theorem check0_mem_dual (p : Condition) :
    ForcesMem actualNames p (.checkNat 0) .dual := by
  apply (forcesMem_iff actualNames _ _ _).mpr
  intro t ht
  obtain ⟨q,hqt,hq⟩ := bit_decision t 0
  rcases hq with hq | hq
  · exact ⟨q,hqt,.checkNat 0,singleBit false,by left;rfl,
      (singleBit_le_iff q false).mpr hq,check_nat_self 0 q⟩
  · exact ⟨q,hqt,.checkNat 0,singleBit true,by right;rfl,
      (singleBit_le_iff q true).mpr hq,check_nat_self 0 q⟩

private theorem check0_mem_check1 (p : Condition) :
    ForcesMem actualNames p (.checkNat 0) (.checkNat 1) := by
  apply (forcesMem_iff actualNames _ _ _).mpr
  intro q hq
  exact ⟨q,le_rfl,.checkNat 0,emptyCondition,⟨0,by decide,rfl⟩,weakest q,check_nat_self 0 q⟩

/-- Exercise 22.3: the true two-alternative name is forced equal to the
true singleton check name by the empty condition, which extends neither
of the two alternatives.
Math Workspace anchor: h-c844cd3896166187 -/
theorem dual_name_example :
    ForcesEq actualNames emptyCondition .dual (.checkNat 1) ∧
    ¬ emptyCondition ≤ singleBit false ∧ ¬ emptyCondition ≤ singleBit true := by
  refine ⟨?_,?_,?_⟩
  · apply (forcesEq_iff actualNames _ _ _).mpr
    constructor
    · apply (forcesSub_iff actualNames _ _ _).mpr
      intro ρ r h q hq hqr
      change (ρ,r) ∈ ({(.checkNat 0,singleBit false),(.checkNat 0,singleBit true)} :
          Set (Code × Condition)) at h
      rcases (Set.mem_insert_iff.mp h) with he | he
      · cases he; exact ⟨q,le_rfl,check0_mem_check1 q⟩
      · have he' := Set.mem_singleton_iff.mp he
        cases he'; exact ⟨q,le_rfl,check0_mem_check1 q⟩
    · apply (forcesSub_iff actualNames _ _ _).mpr
      intro ρ r h q hq hqr
      obtain ⟨m,hm,he⟩ := h
      cases he
      have hz : m = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hm)
      subst m
      exact ⟨q,le_rfl,check0_mem_dual q⟩
  · intro h
    exact Finset.notMem_empty 0 ((singleBit_le_iff _ _).mp h).choose
  · intro h
    exact Finset.notMem_empty 0 ((singleBit_le_iff _ _).mp h).choose

/-- The actual set of successor ranks of labelled children, needed to
verify exact name rank rather than merely a decreasing upper bound. -/
def rankSteps (τ : Code) : Set Ordinal :=
  {a | ∃ ρ r, (ρ,r) ∈ actualNames.children τ ∧ a = succ (actualNames.rank ρ)}

theorem rank_exact_finite :
    actualNames.rank (.checkNat 0) = sSup (rankSteps (.checkNat 0)) ∧
    actualNames.rank (.checkNat 1) = sSup (rankSteps (.checkNat 1)) ∧
    actualNames.rank .toggle = sSup (rankSteps .toggle) ∧ actualNames.rank .toggle = 2 := by
  have h0 : rankSteps (.checkNat 0) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨ρ,r,h,_⟩
    obtain ⟨m,hm,_⟩ := h
    exact Nat.not_lt_zero m hm
  have h1 : rankSteps (.checkNat 1) = {1} := by
    ext a
    constructor
    · rintro ⟨ρ,r,h,he⟩
      obtain ⟨m,hm,hp⟩ := h
      cases hp
      have hz : m = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hm)
      subst m
      simpa [actualNames,codeRank,succ_eq_add_one,one_add_one_eq_two] using he
    · intro h
      have he : a = 1 := Set.mem_singleton_iff.mp h
      exact ⟨.checkNat 0,emptyCondition,⟨0,by decide,rfl⟩,by
        simpa [actualNames,codeRank,succ_eq_add_one,one_add_one_eq_two] using he⟩
  have h2 : rankSteps .toggle = {2} := by
    ext a
    constructor
    · rintro ⟨ρ,r,h,he⟩
      have hp : (ρ,r) = (.checkNat 1,singleBit true) := Set.mem_singleton_iff.mp h
      cases hp
      simpa [actualNames,codeRank,succ_eq_add_one,one_add_one_eq_two] using he
    · intro h
      have he : a = 2 := Set.mem_singleton_iff.mp h
      exact ⟨.checkNat 1,singleBit true,rfl,by
        simpa [actualNames,codeRank,succ_eq_add_one,one_add_one_eq_two] using he⟩
  simp [h0,h1,h2,actualNames,codeRank]

private theorem check_one_value {G : Set Condition} (hG : IsFilter G) :
    value actualNames G (.checkNat 1) = {∅} := by
  rw [check_nat_value hG 1]
  calc
    (↑(1 : ℕ) : Ordinal).toZFSet = ((0 : Ordinal)+1).toZFSet := by simp
    _ = {∅} := by rw [Ordinal.toZFSet_add_one,Ordinal.toZFSet_zero]; rfl

theorem toggle_value_selected {G : Set Condition} (hG : IsFilter G)
    (h1 : singleBit true ∈ G) : value actualNames G .toggle = {{∅}} := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,h,_,he⟩ := (mem_value actualNames G _ x).mp hx
    have hp : (ρ,r) = (.checkNat 1,singleBit true) := Set.mem_singleton_iff.mp h
    cases hp
    rw [check_one_value hG] at he
    exact ZFSet.mem_singleton.mpr he.symm
  · intro hx
    exact (mem_value actualNames G _ x).mpr
      ⟨.checkNat 1,singleBit true,rfl,h1,(check_one_value hG).trans (ZFSet.mem_singleton.mp hx).symm⟩

theorem toggle_value_unselected {G : Set Condition} (hG : IsFilter G)
    (h0 : singleBit false ∈ G) : value actualNames G .toggle = ∅ := by
  have hn : singleBit true ∉ G := by
    intro h1
    obtain ⟨r,_,hr0,hr1⟩ := hG.directed h0 h1
    exact Bool.false_ne_true (bit_unique ((singleBit_le_iff r false).mp hr0)
      ((singleBit_le_iff r true).mp hr1))
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,h,hr,_⟩ := (mem_value actualNames G _ x).mp hx
    have hp : (ρ,r) = (.checkNat 1,singleBit true) := Set.mem_singleton_iff.mp h
    cases hp
    exact False.elim (hn hr)
  · intro hx
    simp at hx

private def principal (p : Condition) : Set Condition := {q | p ≤ q}

private theorem principal_mem (p : Condition) : p ∈ principal p := by
  change p ≤ p
  exact le_rfl

private theorem principal_filter (p : Condition) : IsFilter (principal p) := by
  constructor
  · exact ⟨p,principal_mem p⟩
  · intro q r hr hrq
    change p ≤ q
    exact le_trans hr hrq
  · intro q r hq hr
    exact ⟨p,principal_mem p,hq,hr⟩

/-- Exercise 22.5: exact name rank two (child-rank suprema verified),
and actual value set ranks two and zero for the two incompatible choices.
Math Workspace anchor: h-7edc2c0221a75bcf -/
theorem toggle_rank_example :
    actualNames.rank (.checkNat 0) = sSup (rankSteps (.checkNat 0)) ∧
    actualNames.rank (.checkNat 1) = sSup (rankSteps (.checkNat 1)) ∧
    actualNames.rank .toggle = sSup (rankSteps .toggle) ∧
    actualNames.rank .toggle = 2 ∧
    (∀ (G : Set Condition), IsFilter G → singleBit true ∈ G →
      value actualNames G .toggle = {{∅}} ∧ (value actualNames G .toggle).rank = 2) ∧
    (∀ (G : Set Condition), IsFilter G → singleBit false ∈ G →
      value actualNames G .toggle = ∅ ∧ (value actualNames G .toggle).rank = 0) ∧
    (∀ G, (value actualNames G .toggle).rank ≤ actualNames.rank .toggle) ∧
    (∃ G₀ G₁ : Set Condition, IsFilter G₀ ∧ IsFilter G₁ ∧
      singleBit false ∈ G₀ ∧ singleBit true ∈ G₁) := by
  obtain ⟨h0,h1,h2,h3⟩ := rank_exact_finite
  refine ⟨h0,h1,h2,h3,?_,?_,fun G => value_rank_le actualNames G .toggle,
    ⟨principal (singleBit false),principal (singleBit true),principal_filter _,
       principal_filter _,principal_mem _,principal_mem _⟩⟩
  · intro G hG htrue
    have h := toggle_value_selected hG htrue
    refine ⟨h,?_⟩
    rw [h,ZFSet.rank_singleton,ZFSet.rank_singleton,ZFSet.rank_empty]
    simp [succ_eq_add_one,one_add_one_eq_two]
  · intro G hG hfalse
    have h := toggle_value_unselected hG hfalse
    exact ⟨h,h ▸ ZFSet.rank_empty⟩

/-- The actual ZF set of old conditions picked by G, not an assumed
internal predicate or a sequence of labels. -/
noncomputable def actualFilterSet {P : Type u} (M : ZFSet.{u})
    (labels : P → M) (G : Set P) : ZFSet.{u} :=
  ZFSet.range fun p : G => (labels p.1).1

/-- The true name of the generic filter. The old presentation is assumed
to contain precisely this name code; its evaluation is not assumed. -/
theorem filter_name_value {N P : Type u} (A : Names N P)
    (M : ZFSet.{u}) (hM : M.IsTransitive) (top : P) (G : Set P) (htop : top ∈ G)
    (check : M → N) (hcheck : CheckCodes A M top check)
    (labels : P → M) (τ : N)
    (hname : A.children τ = {pr | ∃ p : P, pr = (check (labels p),p)}) :
    value A G τ = actualFilterSet M labels G ∧ actualFilterSet M labels G ∈ Extension A G := by
  have he : value A G τ = actualFilterSet M labels G := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨ρ,r,hr,hG,he⟩ := (mem_value A G τ x).mp hx
      rw [hname] at hr
      obtain ⟨p,hp⟩ := hr
      cases hp
      exact ZFSet.mem_range.mpr ⟨⟨r,hG⟩,(check_value A M hM top G htop check hcheck (labels r)).symm.trans he⟩
    · intro hx
      obtain ⟨p,hp⟩ := ZFSet.mem_range.mp hx
      refine (mem_value A G τ x).mpr ⟨check (labels p.1),p.1,?_,p.2,?_⟩
      · rw [hname]
        exact ⟨p.1,rfl⟩
      · exact (check_value A M hM top G htop check hcheck _).trans hp
  exact ⟨he,he ▸ ZFSet.mem_range.mpr ⟨τ,rfl⟩⟩

/-- True Kuratowski graphs for the actual finite conditions and for full
binary sequences, with the ordinary von Neumann numerals for bits. -/
noncomputable def bitSet (b : Bool) : ZFSet :=
  if b then (1 : Ordinal).toZFSet else (0 : Ordinal).toZFSet

noncomputable def entry (n : ℕ) (b : Bool) : ZFSet :=
  ((n : Ordinal).toZFSet).pair (bitSet b)

noncomputable def conditionGraph (p : Condition) : ZFSet :=
  ZFSet.range fun i : p.dom => entry i.1 (p.value i)

noncomputable def sequenceGraph (c : ℕ → Bool) : ZFSet :=
  ZFSet.range fun n : ℕ => entry n (c n)

private theorem condition_entry (p : Condition) {x : ZFSet} :
    x ∈ conditionGraph p ↔ ∃ n b, Holds p n b ∧ entry n b = x := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ZFSet.mem_range.mp h
    exact ⟨i.1,p.value i,⟨i.2,rfl⟩,hi⟩
  · rintro ⟨n,b,⟨hn,he⟩,hx⟩
    exact ZFSet.mem_range.mpr ⟨⟨n,hn⟩,by rw [he,hx]⟩

private theorem bitSet_injective : Function.Injective bitSet := by
  intro a b h
  cases a <;> cases b <;> try rfl
  · have hf : (0 : Ordinal) = 1 := Ordinal.toZFSet_injective (by simpa [bitSet] using h)
    exact False.elim (zero_ne_one hf)
  · have hf : (1 : Ordinal) = 0 := Ordinal.toZFSet_injective (by simpa [bitSet] using h)
    exact False.elim (one_ne_zero hf)

private theorem entry_injective {n m : ℕ} {b d : Bool} (h : entry n b = entry m d) :
    n = m ∧ b = d := by
  obtain ⟨hn,hb⟩ := ZFSet.pair_inj.mp h
  exact ⟨Nat.cast_injective (R := Ordinal) (Ordinal.toZFSet_injective hn),bitSet_injective hb⟩

theorem condition_graph_holds (p : Condition) (n : ℕ) (b : Bool) :
    entry n b ∈ conditionGraph p ↔ Holds p n b := by
  constructor
  · intro h
    obtain ⟨m,d,hd,he⟩ := (condition_entry p).mp h
    obtain ⟨hm,hb⟩ := entry_injective he
    subst m
    subst d
    exact hd
  · exact fun h => (condition_entry p).mpr ⟨n,b,h,rfl⟩

theorem condition_graph_injective : Function.Injective conditionGraph := by
  intro p q he
  have hh (n : ℕ) (b : Bool) : Holds p n b ↔ Holds q n b := by
    rw [← condition_graph_holds p n b, ← condition_graph_holds q n b, he]
  obtain ⟨dp,vp⟩ := p
  obtain ⟨dq,vq⟩ := q
  have hd : dp = dq := by
    ext i
    constructor
    · intro hi
      exact ((hh i (vp ⟨i,hi⟩)).mp ⟨hi,rfl⟩).choose
    · intro hi
      exact ((hh i (vq ⟨i,hi⟩)).mpr ⟨hi,rfl⟩).choose
  subst dq
  congr
  funext i
  exact ((hh i.1 (vp i)).mp ⟨i.2,rfl⟩).choose_spec.symm

theorem sequence_graph_injective : Function.Injective sequenceGraph := by
  intro c d he
  funext n
  have h : entry n (c n) ∈ sequenceGraph d := by
    rw [← he]
    exact ZFSet.mem_range.mpr ⟨n,rfl⟩
  obtain ⟨m,hm⟩ := ZFSet.mem_range.mp h
  obtain ⟨heq,hb⟩ := entry_injective hm
  subst m
  exact hb.symm

/-- Actual union of the ZF graphs of the selected conditions is the actual
graph of the union sequence. -/
theorem union_filter_graph (M : ZFSet) (labels : Condition → M)
    (hlabels : ∀ p, (labels p).1 = conditionGraph p)
    (G : Set Condition) (c : ℕ → Bool)
    (hU : MathLibrary.Logic.CohenReal.IsUnion G c) :
    (actualFilterSet M labels G).sUnion = sequenceGraph c := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨p,hp,hxp⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨q,hq⟩ := ZFSet.mem_range.mp hp
    rw [← hq,hlabels q.1] at hxp
    obtain ⟨n,b,hnb,he⟩ := (condition_entry q.1).mp hxp
    have hc : c n = b := (hU n b).mpr ⟨q.1,q.2,hnb⟩
    exact ZFSet.mem_range.mpr ⟨n,by rw [hc,he]⟩
  · intro hx
    obtain ⟨n,hn⟩ := ZFSet.mem_range.mp hx
    obtain ⟨q,hq,hqc⟩ := (hU n (c n)).mp rfl
    refine ZFSet.mem_sUnion.mpr ⟨(labels q).1, ZFSet.mem_range.mpr ⟨⟨q,hq⟩,rfl⟩,?_⟩
    rw [hlabels q]
    exact (condition_entry q).mpr ⟨n,c n,hqc,hn⟩

/-- The actual old complete sequences are defined by membership of their
real graph in M. -/
def oldSequences (M : ZFSet) : Set (ℕ → Bool) := {c | sequenceGraph c ∈ M}

/-- Exercise 22.4, actual external name value and its non-membership in
the old set in the Cohen case. Old name availability, real finite graph
codes, local union closure, coordinates and old diagonal requirements
are explicit; no internal ZFC model is generated by these assumptions.
Math Workspace anchor: h-bf507c985ee86b7e -/
theorem generic_filter_name_example {N : Type}
    (A : Names N Condition) (M : ZFSet) (hM : M.IsTransitive)
    (G : Set Condition) (𝒟 : Set (Set Condition)) (hG : Generic 𝒟 G)
    (check : M → N) (hcheck : CheckCodes A M emptyCondition check)
    (labels : Condition → M) (hlabels : ∀ p, (labels p).1 = conditionGraph p)
    (τ : N) (hname : A.children τ = {pr | ∃ p : Condition, pr = (check (labels p),p)})
    (hUnion : ∀ a ∈ M, a.sUnion ∈ M)
    (hcoord : ∀ n, Coordinate n ∈ 𝒟)
    (hdiag : ∀ c ∈ oldSequences M, MathLibrary.Logic.CohenReal.Diagonal c ∈ 𝒟) :
    value A G τ = actualFilterSet M labels G ∧
    actualFilterSet M labels G ∈ Extension A G ∧ actualFilterSet M labels G ∉ M := by
  have hG' : MathLibrary.Logic.CohenReal.Generic 𝒟 G :=
    ⟨⟨hG.1.nonempty,hG.1.weakClosed,hG.1.directed⟩,hG.2⟩
  obtain ⟨hv,hExt⟩ := filter_name_value A M hM emptyCondition G (empty_mem hG.1)
    check hcheck labels τ hname
  refine ⟨hv,hExt,?_⟩
  intro hOld
  obtain ⟨c,hc,_⟩ := (MathLibrary.Logic.CohenReal.cohen_real_correspondence
    𝒟 (oldSequences M) hcoord hdiag).1 G hG'
  have hu := union_filter_graph M labels hlabels G c hc.1
  have hm : (actualFilterSet M labels G).sUnion ∈ M := hUnion _ hOld
  apply hc.2.1
  change sequenceGraph c ∈ M
  exact hu ▸ hm

end MathLibrary.Logic.AtomicForcingExamples
