import MathLibrary.Logic.AtomicForcingExamples
import MathLibrary.Logic.CohenExamples

namespace MathLibrary.Logic.FormulaForcingExamples

open Set Ordinal Order ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
open MathLibrary.Logic.FiniteLevyReflection (Formula Relative Realize)
open MathLibrary.Logic.CohenReal (Condition Holds Coordinate coordinate_dense)
open MathLibrary.Logic.AtomicForcingExamples (Code actualNames cohenOrder emptyCondition weakest singleBit check_nat_value cohen_name_value)
attribute [local instance] cohenOrder
universe u

/-- Universal and disjunction exactly in the source's primitive basis. -/
def allF {n : ℕ} (φ : Formula (n+1)) : Formula n := .neg (.ex (.neg φ))
def orF {n : ℕ} (φ ψ : Formula n) : Formula n := .neg (.conj (.neg φ) (.neg ψ))

/-- Exercise 23.1: under the actual recursive forcing definitions, the
universal quantifier ranges over every old name at the same condition.
Math Workspace anchor: h-33e735eb99b2cde4 -/
theorem universal_name_iff {N P : Type u} [Preorder P] (A : Names N P)
    {n : ℕ} (φ : Formula (n+1)) (s : Fin n → N) (p : P) :
    Forces A (allF φ) s p ↔ ∀ τ : N, Forces A φ (Fin.cons τ s) p := by
  classical
  constructor
  · intro h τ
    apply density_reflection A φ (Fin.cons τ s) p
    intro q hqp
    by_contra! hnone
    have hn : Forces A (.neg φ) (Fin.cons τ s) q := fun r hr hf => hnone r hf hr
    have he : Forces A (.ex (.neg φ)) s q := by
      intro r hr
      exact ⟨r,le_rfl,τ,stronger A (.neg φ) (Fin.cons τ s) hr hn⟩
    exact h q hqp he
  · intro h q hqp he
    obtain ⟨r,hr,τ,hτ⟩ := he q le_rfl
    exact hτ r le_rfl (stronger A φ (Fin.cons τ s) (hr.trans hqp) (h τ))

/-- Exercise 23.5, real density (not one condition) of the disjunctive
forcing choices below p. Proven directly via (23.1).
Math Workspace anchor: h-2f0186e4bf3b38c8 -/
theorem disjunction_dense_iff {N P : Type u} [Preorder P] (A : Names N P)
    {n : ℕ} (φ ψ : Formula n) (s : Fin n → N) (p : P) :
    Forces A (orF φ ψ) s p ↔
      DenseBelow p {q | q ≤ p ∧ (Forces A φ s q ∨ Forces A ψ s q)} := by
  classical
  constructor
  · intro h q hqp
    by_contra! hnone
    have hnφ : Forces A (.neg φ) s q :=
      fun r hr hf => hnone r ⟨hr.trans hqp,Or.inl hf⟩ hr
    have hnψ : Forces A (.neg ψ) s q :=
      fun r hr hf => hnone r ⟨hr.trans hqp,Or.inr hf⟩ hr
    exact h q hqp ⟨hnφ,hnψ⟩
  · intro h q hqp hn
    obtain ⟨r,⟨_,hr⟩,hrq⟩ := h q hqp
    rcases hr with hr | hr
    · exact hn.1 r hrq hr
    · exact hn.2 r hrq hr

/-- Adjoin true check-ω, the mixed zero/one name, and first-later-one names
to the already verified concrete atomic name presentation, preserving
all old child graphs exactly. -/
abbrev FullCode := Code ⊕ (Bool ⊕ ℕ)

def natName (n : ℕ) : FullCode := .inl (.checkNat n)
def cohenName : FullCode := .inl .cohen
def omegaName : FullCode := .inr (.inl false)
def mixName : FullCode := .inr (.inl true)

/-- Finite condition deciding that k is first 1 strictly after n. -/
def leastBitCondition (n k : ℕ) (p : Condition) : Prop :=
  Holds p k true ∧ ∀ i, n < i → i < k → Holds p i false

/-- True name for the first later one-bit: its actual child graph contains
each old ordinal j<k labelled by a condition deciding that first hit k. -/
def leastName (n : ℕ) : FullCode := .inr (.inr n)

def extraChildren : FullCode → Set (FullCode × Condition)
  | .inl a => {pr | ∃ ρ r, (ρ,r) ∈ actualNames.children a ∧ pr = (.inl ρ,r)}
  | .inr (.inl false) => {pr | ∃ n : ℕ, pr = (natName n,emptyCondition)}
  | .inr (.inl true) => {(natName 0,singleBit true)}
  | .inr (.inr n) => {pr | ∃ k j p, n < k ∧ j < k ∧ leastBitCondition n k p ∧
      pr = (natName j,p)}

noncomputable def extraRank : FullCode → Ordinal
  | .inl a => actualNames.rank a
  | .inr (.inl false) => ω
  | .inr (.inl true) => 1
  | .inr (.inr _) => ω

noncomputable def fullNames : Names FullCode Condition where
  children := extraChildren
  rank := extraRank
  lower := by
    intro τ ρ r h
    cases τ with
    | inl a =>
      obtain ⟨ρ',r',hρ,he⟩ := h
      cases he
      exact actualNames.lower a ρ' r hρ
    | inr b =>
      cases b with
      | inl b =>
        cases b
        · obtain ⟨n,he⟩ := h
          cases he
          exact Ordinal.natCast_lt_omega0 n
        · have he : (ρ,r) = (natName 0,singleBit true) := Set.mem_singleton_iff.mp h
          cases he
          exact zero_lt_one
      | inr n =>
        obtain ⟨k,j,p,_,_,_,he⟩ := h
        cases he
        exact Ordinal.natCast_lt_omega0 j

private theorem old_values (G : Set Condition) (a : Code) :
    value fullNames G (.inl a) = value actualNames G a := by
  induction a using (InvImage.wf actualNames.rank Ordinal.lt_wf).induction with
  | h a ih =>
    apply ZFSet.ext
    intro x
    constructor
    · intro h
      obtain ⟨ρ,r,hρ,hG,he⟩ := (mem_value fullNames G _ x).mp h
      obtain ⟨ρ',r',hρ',hp⟩ := hρ
      cases hp
      exact (mem_value actualNames G a x).mpr
        ⟨ρ',r,hρ',hG,(ih ρ' (actualNames.lower a ρ' r hρ')).symm.trans he⟩
    · intro h
      obtain ⟨ρ,r,hρ,hG,he⟩ := (mem_value actualNames G a x).mp h
      exact (mem_value fullNames G _ x).mpr ⟨.inl ρ,r,⟨ρ,r,hρ,rfl⟩,hG,
        (ih ρ (actualNames.lower a ρ r hρ)).trans he⟩

private theorem value_nat {G : Set Condition} (hG : IsFilter G) (n : ℕ) :
    value fullNames G (natName n) = (n : Ordinal).toZFSet :=
  (old_values G _).trans (check_nat_value hG n)

private theorem top_mem {G : Set Condition} (hG : IsFilter G) : emptyCondition ∈ G := by
  obtain ⟨p,hp⟩ := hG.nonempty
  exact hG.weakClosed hp (weakest p)

private theorem value_omega {G : Set Condition} (hG : IsFilter G) :
    value fullNames G omegaName = (ω : Ordinal).toZFSet := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,hρ,_,he⟩ := (mem_value fullNames G _ x).mp hx
    obtain ⟨n,hn⟩ := hρ
    cases hn
    exact Ordinal.mem_toZFSet_iff.mpr
      ⟨n,Ordinal.natCast_lt_omega0 n,(value_nat hG n).symm.trans he⟩
  · intro hx
    obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ho
    subst o
    exact (mem_value fullNames G _ _).mpr
      ⟨natName n,emptyCondition,⟨n,rfl⟩,top_mem hG,(value_nat hG n).trans he⟩

private theorem member_cohen {G : Set Condition} (hG : IsFilter G) (n : ℕ) :
    value fullNames G (natName n) ∈ value fullNames G cohenName ↔
      ∃ p ∈ G, Holds p n true := by
  rw [value_nat hG]
  change (n : Ordinal).toZFSet ∈ value fullNames G (.inl .cohen) ↔ _
  rw [old_values]
  exact cohen_name_value hG n

private theorem bit_unique {p : Condition} {n : ℕ} {b b' : Bool}
    (h : Holds p n b) (h' : Holds p n b') : b = b' := by
  obtain ⟨hn,he⟩ := h
  obtain ⟨hn',he'⟩ := h'
  exact he.symm.trans he'

private theorem one_holds (b : Bool) : Holds (singleBit b) 0 b :=
  ⟨Finset.mem_singleton_self _,rfl⟩

private theorem extends_one (p : Condition) (b : Bool) (h : Holds p 0 b) :
    p ≤ singleBit b := by
  rintro n a ⟨hn,he⟩
  have hz : n = 0 := Finset.mem_singleton.mp hn
  change b = a at he
  subst n
  subst a
  exact h

private theorem zero_excludes {G : Set Condition} (hG : IsFilter G) (n : ℕ)
    {p : Condition} (hp : p ∈ G) (hbit : Holds p n false) :
    ¬ value fullNames G (natName n) ∈ value fullNames G cohenName := by
  intro h
  obtain ⟨q,hq,h1⟩ := (member_cohen hG n).mp h
  obtain ⟨r,_,hrp,hrq⟩ := hG.directed hp hq
  exact Bool.false_ne_true (bit_unique (hrp n false hbit) (hrq n true h1))

private theorem one_includes {G : Set Condition} (hG : IsFilter G) (n : ℕ)
    {p : Condition} (hp : p ∈ G) (hbit : Holds p n true) :
    value fullNames G (natName n) ∈ value fullNames G cohenName :=
  (member_cohen hG n).mpr ⟨p,hp,hbit⟩

private theorem split_generic {𝒟 : Set (Set Condition)} {G : Set Condition}
    (hG : Generic 𝒟 G) (hcoord : Coordinate 0 ∈ 𝒟) :
    singleBit false ∈ G ∨ singleBit true ∈ G := by
  obtain ⟨p,hp,hn⟩ := hG.2 (Coordinate 0) hcoord (coordinate_dense 0)
  change 0 ∈ p.dom at hn
  cases h : p.value ⟨0,hn⟩
  · exact Or.inl (hG.1.weakClosed hp (extends_one p false ⟨hn,h⟩))
  · exact Or.inr (hG.1.weakClosed hp (extends_one p true ⟨hn,h⟩))

private theorem mix_value_true {G : Set Condition} (hG : IsFilter G)
    (h : singleBit true ∈ G) :
    value fullNames G mixName = (1 : Ordinal).toZFSet := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,hρ,_,he⟩ := (mem_value fullNames G _ x).mp hx
    have hp : (ρ,r) = (natName 0,singleBit true) := Set.mem_singleton_iff.mp hρ
    cases hp
    exact Ordinal.mem_toZFSet_iff.mpr ⟨0,zero_lt_one,(by simpa using (value_nat hG 0).symm.trans he)⟩
  · intro hx
    obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have h0 : o = 0 := (Order.lt_one_iff.mp ho)
    subst o
    exact (mem_value fullNames G _ x).mpr
      ⟨natName 0,singleBit true,rfl,h,by simpa using (value_nat hG 0).trans he⟩

private theorem mix_value_false {G : Set Condition} (hG : IsFilter G)
    (h : singleBit false ∈ G) :
    value fullNames G mixName = (0 : Ordinal).toZFSet := by
  have hn : singleBit true ∉ G := by
    intro ht
    obtain ⟨r,_,hrf,hrt⟩ := hG.directed h ht
    exact Bool.false_ne_true (bit_unique (hrf 0 false (one_holds false)) (hrt 0 true (one_holds true)))
  rw [Ordinal.toZFSet_zero]
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,hρ,hG',_⟩ := (mem_value fullNames G _ x).mp hx
    have hp : (ρ,r) = (natName 0,singleBit true) := Set.mem_singleton_iff.mp hρ
    cases hp
    exact False.elim (hn hG')
  · simp

def bitAtom : Formula 2 := .member 0 1

def atomEnv (n : ℕ) : Fin 2 → FullCode := ![natName n,cohenName]

private theorem bit_truth (G : Set Condition) (n : ℕ) :
    Truth fullNames G bitAtom (atomEnv n) ↔
      value fullNames G (natName n) ∈ value fullNames G cohenName := by
  rfl

/-- Exercise 23.2: actual excluded middle is forced at the empty condition
while neither disjunct is, and the indicated actual strengthenings decide them.
Math Workspace anchor: h-85c119aabccb457c -/
theorem cohen_disjunction_example (𝒟 : Set (Set Condition))
    (hOld : OldFormulaRequirements fullNames 𝒟) (hcount : 𝒟.Countable) :
    Forces fullNames (orF bitAtom (.neg bitAtom)) (atomEnv 0) emptyCondition ∧
    ¬ Forces fullNames bitAtom (atomEnv 0) emptyCondition ∧
    ¬ Forces fullNames (.neg bitAtom) (atomEnv 0) emptyCondition ∧
    Forces fullNames bitAtom (atomEnv 0) (singleBit true) ∧
    Forces fullNames (.neg bitAtom) (atomEnv 0) (singleBit false) := by
  have sem {n : ℕ} (φ : Formula n) (s : Fin n → FullCode) (p : Condition) :
      Forces fullNames φ s p ↔ ∀ G, Generic 𝒟 G → p ∈ G → Truth fullNames G φ s :=
    (full_truth_and_semantics fullNames 𝒟 hOld).2 hcount φ s p
  have h1 : Forces fullNames bitAtom (atomEnv 0) (singleBit true) := by
    apply (sem bitAtom (atomEnv 0) _).mpr
    intro G hG hp
    exact (bit_truth G 0).mpr (one_includes hG.1 0 hp (one_holds true))
  have h0 : Forces fullNames (.neg bitAtom) (atomEnv 0) (singleBit false) := by
    apply (sem (.neg bitAtom) (atomEnv 0) _).mpr
    intro G hG hp
    change ¬ Truth fullNames G bitAtom (atomEnv 0)
    exact fun ht => zero_excludes hG.1 0 hp (one_holds false) ((bit_truth G 0).mp ht)
  refine ⟨?_,?_,?_,h1,h0⟩
  · apply (disjunction_dense_iff fullNames bitAtom (.neg bitAtom) (atomEnv 0) _).mpr
    intro q hq
    obtain ⟨r,hr,hrq⟩ := decision_dense fullNames bitAtom (atomEnv 0) q
    exact ⟨r,⟨hrq.trans hq,hr⟩,hrq⟩
  · intro h
    exact h0 _ le_rfl (stronger fullNames bitAtom (atomEnv 0) (weakest _) h)
  · intro h
    exact h _ (weakest _) h1

/-- The source's warning has an actual concrete counterexample: a single
strengthening forces a disjunct, but the repeated positive disjunction
is not forced at the empty condition.
Math Workspace anchor: h-2f0186e4bf3b38c8 -/
theorem one_strengthening_not_density (𝒟 : Set (Set Condition))
    (hOld : OldFormulaRequirements fullNames 𝒟) (hcount : 𝒟.Countable) :
    (∃ q ≤ emptyCondition, Forces fullNames bitAtom (atomEnv 0) q ∨
      Forces fullNames bitAtom (atomEnv 0) q) ∧
    ¬ Forces fullNames (orF bitAtom bitAtom) (atomEnv 0) emptyCondition := by
  obtain ⟨_,_,_,h1,h0⟩ := cohen_disjunction_example 𝒟 hOld hcount
  refine ⟨⟨singleBit true,weakest _,Or.inl h1⟩,?_⟩
  intro h
  obtain ⟨r,⟨_,hr⟩,hr0⟩ := (disjunction_dense_iff fullNames bitAtom bitAtom (atomEnv 0) _).mp
    h (singleBit false) (weakest _)
  exact h0 r hr0 (hr.elim id id)

/-- Formula in which the single witness x is at position 0, followed by
the actual zero, the actual Cohen name and the actual one. -/
def branchFormula : Formula 4 :=
  orF (.conj (.neg (.member 1 2)) (.equal 0 1))
      (.conj (.member 1 2) (.equal 0 3))

def branchBaseEnv : Fin 3 → FullCode := ![natName 0,cohenName,natName 1]

def branchEnv (x : FullCode) : Fin 4 → FullCode :=
  Fin.cons x branchBaseEnv

private theorem branch_truth (G : Set Condition) (x : FullCode) :
    Truth fullNames G branchFormula (branchEnv x) ↔
      ((¬ value fullNames G (natName 0) ∈ value fullNames G cohenName) ∧
        value fullNames G x = value fullNames G (natName 0)) ∨
      (value fullNames G (natName 0) ∈ value fullNames G cohenName ∧
        value fullNames G x = value fullNames G (natName 1)) := by
  change ¬ (¬(_ ∧ _) ∧ ¬ (_ ∧ _)) ↔ _
  tauto

/-- Exercise 23.3: a genuine mixed name is a single forced witness, but
no fixed genuine old natural number name is such a witness.
Math Workspace anchor: h-be741765c9acb29b -/
theorem mixed_witness_example (𝒟 : Set (Set Condition))
    (hOld : OldFormulaRequirements fullNames 𝒟) (hcount : 𝒟.Countable)
    (hcoordinate : Coordinate 0 ∈ 𝒟) :
    Forces fullNames branchFormula (branchEnv mixName) emptyCondition ∧
    Forces fullNames (.ex branchFormula) branchBaseEnv emptyCondition ∧
    (∀ n, ¬ Forces fullNames branchFormula (branchEnv (natName n)) emptyCondition) ∧
    (∀ G, IsFilter G → singleBit false ∈ G →
      value fullNames G mixName = (0 : Ordinal).toZFSet) ∧
    (∀ G, IsFilter G → singleBit true ∈ G →
      value fullNames G mixName = (1 : Ordinal).toZFSet) := by
  have sem {n : ℕ} (φ : Formula n) (s : Fin n → FullCode) (p : Condition) :
      Forces fullNames φ s p ↔ ∀ G, Generic 𝒟 G → p ∈ G → Truth fullNames G φ s :=
    (full_truth_and_semantics fullNames 𝒟 hOld).2 hcount φ s p
  have hMixed : Forces fullNames branchFormula (branchEnv mixName) emptyCondition := by
    apply (sem branchFormula (branchEnv mixName) emptyCondition).mpr
    intro G hG _
    apply (branch_truth G _).mpr
    rcases split_generic hG hcoordinate with h0 | h1
    · exact Or.inl ⟨zero_excludes hG.1 0 h0 (one_holds false),
        (mix_value_false hG.1 h0).trans (by simpa using (value_nat hG.1 0).symm)⟩
    · exact Or.inr ⟨one_includes hG.1 0 h1 (one_holds true),
        (mix_value_true hG.1 h1).trans (by simpa using (value_nat hG.1 1).symm)⟩
  refine ⟨hMixed,?_,?_,fun _ hg hp => mix_value_false hg hp,fun _ hg hp => mix_value_true hg hp⟩
  · intro q hq
    exact ⟨q,le_rfl,mixName,stronger fullNames branchFormula (branchEnv mixName) hq hMixed⟩
  · intro n h
    obtain ⟨G₀,hp₀,hG₀⟩ := generic_through 𝒟 hcount (singleBit false)
    obtain ⟨G₁,hp₁,hG₁⟩ := generic_through 𝒟 hcount (singleBit true)
    have hzero := (branch_truth G₀ (natName n)).mp
      ((sem branchFormula _ emptyCondition).mp h G₀ hG₀ (top_mem hG₀.1))
    have hone := (branch_truth G₁ (natName n)).mp
      ((sem branchFormula _ emptyCondition).mp h G₁ hG₁ (top_mem hG₁.1))
    have hn0 : n = 0 := by
      have he := hzero.resolve_right (fun hr => zero_excludes hG₀.1 0 hp₀ (one_holds false) hr.1)
      rw [value_nat hG₀.1 n,value_nat hG₀.1 0] at he
      exact Nat.cast_injective (R := Ordinal) (Ordinal.toZFSet_injective he.2)
    have hn1 : n = 1 := by
      have he := hone.resolve_left (fun hl => hl.1 (one_includes hG₁.1 0 hp₁ (one_holds true)))
      rw [value_nat hG₁.1 n,value_nat hG₁.1 1] at he
      exact Nat.cast_injective (R := Ordinal) (Ordinal.toZFSet_injective he.2)
    exact Nat.zero_ne_one (hn0.symm.trans hn1)

/-- True dense condition requirement that some bit strictly after n is 1. -/
def laterOne (n : ℕ) : Set Condition := {p | ∃ k > n, Holds p k true}

theorem later_one_dense (n : ℕ) : Dense (laterOne n) := by
  intro p
  obtain ⟨q,⟨m,hm,hblock⟩,hp⟩ :=
    MathLibrary.Logic.CohenExamples.block_requirement_dense (ℓ := 1) (fun _ => true) (n+1) p
  exact ⟨q,⟨m,Nat.lt_of_succ_le hm,by simpa using hblock (0 : Fin 1)⟩,hp⟩

/-- An actual full generic sequence has a least later 1, and the mixed
child graph chosen above evaluates to that true natural ordinal. -/
private theorem least_name_value {G : Set Condition} (hG : IsFilter G) (c : ℕ → Bool)
    (hU : MathLibrary.Logic.CohenReal.IsUnion G c)
    (hF : G = MathLibrary.Logic.CohenReal.Fragments c)
    (n k : ℕ) (hk : n < k) (hck : c k = true)
    (hm : ∀ i, n < i → i < k → c i = false) :
    value fullNames G (leastName n) = (k : Ordinal).toZFSet := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value fullNames G _ x).mp hx
    obtain ⟨m,j,p,hnm,hjm,hp,hpr⟩ := hρ
    cases hpr
    have hmt : c m = true := (hU m true).mpr ⟨r,hr,hp.1⟩
    have hmk : m = k := by
      rcases lt_trichotomy m k with hlt | heq | hgt
      · exact False.elim (Bool.false_ne_true ((hm m hnm hlt).symm.trans hmt))
      · exact heq
      · have hkf : c k = false := (hU k false).mpr ⟨r,hr,hp.2 k hk hgt⟩
        exact False.elim (Bool.false_ne_true (hkf.symm.trans hck))
    subst m
    exact Ordinal.mem_toZFSet_iff.mpr ⟨j,Nat.cast_lt.mpr hjm,(value_nat hG j).symm.trans he⟩
  · intro hx
    obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨j,hj⟩ := Ordinal.lt_omega0.mp (ho.trans (Ordinal.natCast_lt_omega0 k))
    subst o
    have hjk : j < k := Nat.cast_lt.mp ho
    let p : Condition := ⟨Finset.range (k+1),fun i => c i.1⟩
    have hf : MathLibrary.Logic.CohenReal.Fragment p c := fun _ _ h => h.choose_spec
    have hpG : p ∈ G := by rw [hF]; exact hf
    have hp : leastBitCondition n k p := by
      refine ⟨⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hck⟩,?_⟩
      intro i hi hik
      exact ⟨Finset.mem_range.mpr (hik.trans (Nat.lt_succ_self k)),hm i hi hik⟩
    exact (mem_value fullNames G _ x).mpr
      ⟨natName j,p,⟨k,j,p,hk,hjk,hp,rfl⟩,hpG,(value_nat hG j).trans he⟩

private theorem actual_later_name {𝒟 : Set (Set Condition)} {G : Set Condition}
    (hG : Generic 𝒟 G) (hcoord : ∀ i, Coordinate i ∈ 𝒟)
    (hLater : ∀ n, laterOne n ∈ 𝒟) (n : ℕ) :
    ∃ k > n, value fullNames G (leastName n) = (k : Ordinal).toZFSet ∧
      value fullNames G (natName k) ∈ value fullNames G cohenName := by
  classical
  have hG' : MathLibrary.Logic.CohenReal.Generic 𝒟 G :=
    ⟨⟨hG.1.nonempty,hG.1.weakClosed,hG.1.directed⟩,hG.2⟩
  obtain ⟨c,hc,_⟩ :=
    (MathLibrary.Logic.CohenReal.cohen_real_correspondence 𝒟 ∅ hcoord (by simp)).1 G hG'
  obtain ⟨p,hp,m,hm,hbit⟩ := hG.2 (laterOne n) (hLater n) (later_one_dense n)
  have hex : ∃ k, n < k ∧ c k = true := ⟨m,hm,(hc.1 m true).mpr ⟨p,hp,hbit⟩⟩
  let k := Nat.find hex
  have hk : n < k ∧ c k = true := Nat.find_spec hex
  have hleast : ∀ i, n < i → i < k → c i = false := by
    intro i hi hik
    cases h : c i
    · rfl
    · exact False.elim (not_le_of_gt hik (Nat.find_min' hex ⟨hi,h⟩))
  exact ⟨k,hk.1,least_name_value hG.1 c hc.1 hc.2.2 n k hk.1 hk.2 hleast,
    (member_cohen hG.1 k).mpr ((hc.1 k true).mp hk.2)⟩

/-- (k∈ω) ∧ (n∈k) ∧ (k∈the Cohen set), in context k,n,ω,c. -/
def largerFormula : Formula 4 :=
  .conj (.member 0 2) (.conj (.member 1 0) (.member 0 3))

def largerEnv (k n : FullCode) : Fin 4 → FullCode := ![k,n,omegaName,cohenName]

def unboundedFormula : Formula 2 :=
  allF (.neg (.conj (.member 0 1) (.neg (.ex largerFormula))))

def unboundedEnv : Fin 2 → FullCode := ![omegaName,cohenName]

private theorem larger_truth (G : Set Condition) (k n : FullCode) :
    Truth fullNames G largerFormula (largerEnv k n) ↔
      value fullNames G k ∈ value fullNames G omegaName ∧
      value fullNames G n ∈ value fullNames G k ∧
      value fullNames G k ∈ value fullNames G cohenName := Iff.rfl

private theorem unbounded_truth (G : Set Condition) :
    Truth fullNames G unboundedFormula unboundedEnv ↔
      ∀ x ∈ Extension fullNames G, x ∈ value fullNames G omegaName →
        ∃ y ∈ Extension fullNames G,
          y ∈ value fullNames G omegaName ∧ x ∈ y ∧ y ∈ value fullNames G cohenName := by
  change (¬ ∃ x, x ∈ Extension fullNames G ∧
    ¬ (¬ (x ∈ value fullNames G omegaName ∧
      ¬ ∃ y, y ∈ Extension fullNames G ∧ y ∈ value fullNames G omegaName ∧
        x ∈ y ∧ y ∈ value fullNames G cohenName))) ↔ _
  classical
  constructor
  · intro h x hx hxω
    by_contra hy
    exact h ⟨x,hx,fun hn => hn ⟨hxω,hy⟩⟩
  · intro h
    rintro ⟨x,hx,hbad⟩
    have hh := not_not.mp hbad
    exact hh.2 (h x hx hh.1)

/-- Exercise 23.4 with an explicit genuine varying least-successor name.
The universal statement is precisely unboundedness of the real Cohen set
within the actual check ω. No fixed natural numeral's membership is
forced by the weakest condition.
Math Workspace anchor: h-73c98130351a86ec -/
theorem unbounded_cohen_example (𝒟 : Set (Set Condition))
    (hOld : OldFormulaRequirements fullNames 𝒟) (hcount : 𝒟.Countable)
    (hcoord : ∀ i, Coordinate i ∈ 𝒟) (hLater : ∀ n, laterOne n ∈ 𝒟) :
    Forces fullNames unboundedFormula unboundedEnv emptyCondition ∧
    (∀ n, Forces fullNames largerFormula (largerEnv (leastName n) (natName n)) emptyCondition) ∧
    (∀ n k : ℕ, n < k → ¬ Forces fullNames bitAtom (atomEnv k) emptyCondition) := by
  have sem {n : ℕ} (φ : Formula n) (s : Fin n → FullCode) (p : Condition) :
      Forces fullNames φ s p ↔ ∀ G, Generic 𝒟 G → p ∈ G → Truth fullNames G φ s :=
    (full_truth_and_semantics fullNames 𝒟 hOld).2 hcount φ s p
  refine ⟨?_,?_,?_⟩
  · apply (sem unboundedFormula unboundedEnv emptyCondition).mpr
    intro G hG _
    apply (unbounded_truth G).mpr
    intro x hx hxω
    rw [value_omega hG.1] at hxω
    obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp hxω
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ho
    subst o
    obtain ⟨k,hk,_,hc⟩ := actual_later_name hG hcoord hLater n
    refine ⟨value fullNames G (natName k),ZFSet.mem_range.mpr ⟨natName k,rfl⟩,?_,?_,hc⟩
    · rw [value_nat hG.1 k,value_omega hG.1]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
    · rw [value_nat hG.1 k,← he]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hk)
  · intro n
    apply (sem largerFormula (largerEnv (leastName n) (natName n)) emptyCondition).mpr
    intro G hG _
    obtain ⟨k,hk,hvalue,hc⟩ := actual_later_name hG hcoord hLater n
    apply (larger_truth G _ _).mpr
    rw [hvalue,value_nat hG.1 n,value_omega hG.1]
    refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hk),?_⟩
    simpa only [value_nat hG.1 k] using hc
  · intro n k _ h
    let q : Condition := ⟨{k},fun _ => false⟩
    obtain ⟨G,hq,hG⟩ := generic_through 𝒟 hcount q
    have ht := (sem bitAtom (atomEnv k) emptyCondition).mp h G hG (top_mem hG.1)
    exact zero_excludes hG.1 k hq ⟨Finset.mem_singleton_self k,rfl⟩ ((bit_truth G k).mp ht)

end MathLibrary.Logic.FormulaForcingExamples
