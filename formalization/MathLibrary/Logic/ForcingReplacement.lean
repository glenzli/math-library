import MathLibrary.Logic.ForcingMaximum

namespace MathLibrary.Logic.ForcingReplacement

open Set ZFSet
open MathLibrary.Logic.FiniteLevyReflection (Formula Relative Realize)
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
open MathLibrary.Logic.ForcingMaximum (Branches Downward MixedChildren maximum_from_old_branches)
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)

/-- The actual source formula with y at variable zero, x at variable one,
and the remaining name parameters. Quantifiers range over Extension G. -/
def Property (G : Set P) {n : ℕ} (φ : Formula (n+2)) (s : Fin n → N)
    (x y : ZFSet.{u}) : Prop :=
  Relative (Extension A G) φ (Fin.cons y (Fin.cons x (fun i => value A G (s i))))

omit [Preorder P] in
private theorem value_cons (G : Set P) {n : ℕ} (τ : N) (s : Fin n → N) :
    (fun i : Fin (n+1) => value A G ((Fin.cons τ s : Fin (n+1) → N) i)) =
      Fin.cons (value A G τ) (fun i => value A G (s i)) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

omit [Preorder P] in
private theorem truth_names (G : Set P) {n : ℕ} (φ : Formula (n+2))
    (s : Fin n → N) (ρ τ : N) :
    Truth A G φ (Fin.cons τ (Fin.cons ρ s)) ↔
      Property A G φ s (value A G ρ) (value A G τ) := by
  unfold Truth Property
  rw [value_cons,value_cons]

/-- Actual totality and uniqueness, relative to the genuine domain of
name values. They are deliberately distinct. -/
def Total (G : Set P) (a : N) {n} (φ : Formula (n+2)) (s : Fin n → N) : Prop :=
  ∀ x ∈ value A G a, ∃ y ∈ Extension A G, Property A G φ s x y

def Functional (G : Set P) (a : N) {n} (φ : Formula (n+2)) (s : Fin n → N) : Prop :=
  ∀ x ∈ value A G a, ∀ y ∈ Extension A G, ∀ z ∈ Extension A G,
    Property A G φ s x y → Property A G φ s x z → y = z

/-- The actual index set used in (24.2): a direct child of a with condition r,
and an actual q stronger than both r and p₀. -/
structure Index (a : N) (p₀ : P) where
  ρ : N
  r : P
  q : P
  entry : (ρ,r) ∈ A.children a
  stronger₀ : q ≤ p₀
  strongerᵣ : q ≤ r

/-- The truth of totality under every generic through p₀ is the precise
external consequence used from the original p₀ forcing statement. -/
theorem entry_forces_exists (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟)
    (hcount : 𝒟.Countable) (a : N) (p₀ : P) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (hTotal : ∀ G, Generic 𝒟 G → p₀ ∈ G → Total A G a φ s)
    (i : Index A a p₀) : Forces A (.ex φ) (Fin.cons i.ρ s) i.q := by
  apply ((full_truth_and_semantics A 𝒟 hOld).2 hcount (.ex φ) (Fin.cons i.ρ s) i.q).mpr
  intro G hG hq
  have hp : p₀ ∈ G := hG.1.weakClosed hq i.stronger₀
  have hr : i.r ∈ G := hG.1.weakClosed hq i.strongerᵣ
  have hmem : value A G i.ρ ∈ value A G a :=
    (mem_value A G a _).mpr ⟨i.ρ,i.r,i.entry,hr,rfl⟩
  obtain ⟨y,hy,hφ⟩ := hTotal G hG hp (value A G i.ρ) hmem
  change ∃ z ∈ Extension A G,
    Relative (Extension A G) φ (Fin.cons z (fun j => value A G ((Fin.cons i.ρ s : Fin (n + 1) → N) j)))
  refine ⟨y,hy,?_⟩
  rw [value_cons]
  exact hφ

/-- The explicit local old-code availability required to use the previous
maximum principle at each actual index. This does not postulate the
desired individual witness forcing. -/
def OldBranchClosure (𝒟 : Set (Set P)) (a : N) (p₀ : P)
    {n : ℕ} (φ : Formula (n+2)) (s : Fin n → N) : Prop :=
  ∀ i : Index A a p₀, Forces A (.ex φ) (Fin.cons i.ρ s) i.q →
    ∃ B : Branches A i.q φ (Fin.cons i.ρ s),
      Downward B.carrier ∈ 𝒟 ∧
        ∃ τ, A.children τ = MixedChildren A B.carrier B.witness

/-- Each actual index has a real witness name which its condition forces,
using the preceding actual external maximum principle. -/
theorem witness_exists (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟)
    (hcount : 𝒟.Countable) (a : N) (p₀ : P) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (hTotal : ∀ G, Generic 𝒟 G → p₀ ∈ G → Total A G a φ s)
    (hBranches : OldBranchClosure A 𝒟 a p₀ φ s)
    (i : Index A a p₀) : ∃ τ, Forces A φ (Fin.cons τ (Fin.cons i.ρ s)) i.q := by
  have hEx := entry_forces_exists A 𝒟 hOld hcount a p₀ φ s hTotal i
  obtain ⟨B,hB,hmix⟩ := hBranches i hEx
  obtain ⟨τ,_,hforce⟩ := maximum_from_old_branches A 𝒟 hOld hcount i.q φ (Fin.cons i.ρ s) B hB hmix
  exact ⟨τ,hforce⟩

/-- External selection of actual witnesses by choice, not a claim that
that externally chosen whole family belongs to the old model. -/
def ValidFamily (a : N) (p₀ : P) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (w : Index A a p₀ → N) : Prop :=
  ∀ i, Forces A φ (Fin.cons (w i) (Fin.cons i.ρ s)) i.q

/-- Exact actual child graph of source (24.2). -/
def ReplacementChildren (a : N) (p₀ : P) (w : Index A a p₀ → N) : Set (N × P) :=
  {pr | ∃ i : Index A a p₀, pr = (w i,i.q)}

/-- Genuine collection property: every source element receives a witness,
and every collected value witnesses the property for some source element.
There is no claim that all possible witnesses occur without functionality. -/
def Collection (G : Set P) (a : N) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (c : ZFSet.{u}) : Prop :=
  (∀ x ∈ value A G a, ∃ y ∈ c, Property A G φ s x y) ∧
  (∀ y ∈ c, ∃ x ∈ value A G a, Property A G φ s x y)

/-- Actual image as the relative subset of the whole name-value domain. -/
noncomputable def Image (G : Set P) (a : N) {n} (φ : Formula (n+2)) (s : Fin n → N) : ZFSet.{u} :=
  (Extension A G).sep (fun y => ∃ x ∈ value A G a, Property A G φ s x y)

/-- Any presented name with the exact source graph (24.2) and any valid
witness family has the collection property. -/
theorem replacement_collection (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟)
    (G : Set P) (hG : Generic 𝒟 G) (a b : N) (p₀ : P) (hp₀ : p₀ ∈ G)
    {n} (φ : Formula (n+2)) (s : Fin n → N) (w : Index A a p₀ → N)
    (hw : ValidFamily A a p₀ φ s w) (hb : A.children b = ReplacementChildren A a p₀ w) :
    Collection A G a φ s (value A G b) := by
  constructor
  · intro x hx
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G a x).mp hx
    obtain ⟨q,hq,hq₀,hqr⟩ := hG.1.directed hp₀ hr
    let i : Index A a p₀ := ⟨ρ,r,q,hρ,hq₀,hqr⟩
    have ht : Truth A G φ (Fin.cons (w i) (Fin.cons i.ρ s)) :=
      (formula_truth A 𝒟 G hG hOld φ _).mpr ⟨q,hq,hw i⟩
    have hprop := (truth_names A G φ s i.ρ (w i)).mp ht
    have hchild : (w i,q) ∈ A.children b := by
      rw [hb]
      exact ⟨i,rfl⟩
    exact ⟨value A G (w i),(mem_value A G b _).mpr ⟨w i,q,hchild,hq,rfl⟩,he ▸ hprop⟩
  · intro y hy
    obtain ⟨τ,q,hτ,hq,he⟩ := (mem_value A G b y).mp hy
    rw [hb] at hτ
    obtain ⟨i,hi⟩ := hτ
    cases hi
    have hr := hG.1.weakClosed hq i.strongerᵣ
    have hx : value A G i.ρ ∈ value A G a := (mem_value A G a _).mpr ⟨i.ρ,i.r,i.entry,hr,rfl⟩
    have ht : Truth A G φ (Fin.cons (w i) (Fin.cons i.ρ s)) :=
      (formula_truth A 𝒟 G hG hOld φ _).mpr ⟨i.q,hq,hw i⟩
    exact ⟨value A G i.ρ,hx,he ▸ (truth_names A G φ s i.ρ (w i)).mp ht⟩

omit [Preorder P] in
/-- Functionality, unlike totality alone, upgrades a genuine collection to
equality with the entire relative image. -/
theorem collection_image (G : Set P) (a b : N) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (hC : Collection A G a φ s (value A G b)) (hFun : Functional A G a φ s) :
    value A G b = Image A G a φ s := by
  have hb : value A G b ∈ Extension A G := ZFSet.mem_range_self (f := value A G) b
  have htrans := extension_transitive A G
  apply ZFSet.ext
  intro y
  rw [Image,ZFSet.mem_sep]
  constructor
  · intro hy
    exact ⟨htrans.mem_trans hy hb,hC.2 y hy⟩
  · rintro ⟨hy,⟨x,hx,hxy⟩⟩
    obtain ⟨z,hz,hxz⟩ := hC.1 x hx
    have hzExt := htrans.mem_trans hz hb
    have he : z = y := hFun x hx z hzExt y hy hxz hxy
    exact he ▸ hz

/-- Math Workspace anchor: h-abcc33483c460de3
The independent collection/replacement semantic construction of source
24.3. External name choice is proved; availability of a whole witness
family and its exact graph code in the old presentation remains local. -/
theorem replacement_and_collection (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟)
    (hcount : 𝒟.Countable) (a : N) (p₀ : P) {n} (φ : Formula (n+2)) (s : Fin n → N)
    (hTotal : ∀ G, Generic 𝒟 G → p₀ ∈ G → Total A G a φ s)
    (hBranches : OldBranchClosure A 𝒟 a p₀ φ s)
    (G : Set P) (hG : Generic 𝒟 G) (hp₀ : p₀ ∈ G) :
    (∀ i : Index A a p₀, Forces A (.ex φ) (Fin.cons i.ρ s) i.q) ∧
    (∃ w, ValidFamily A a p₀ φ s w) ∧
    (∀ (w : Index A a p₀ → N) (b : N), ValidFamily A a p₀ φ s w →
      A.children b = ReplacementChildren A a p₀ w →
      Collection A G a φ s (value A G b) ∧
        (Functional A G a φ s → value A G b = Image A G a φ s)) ∧
    ((∃ (w : Index A a p₀ → N) (b : N), ValidFamily A a p₀ φ s w ∧
        A.children b = ReplacementChildren A a p₀ w) →
      (∃ c ∈ Extension A G, Collection A G a φ s c) ∧
        (Functional A G a φ s → Image A G a φ s ∈ Extension A G)) := by
  have hw (i : Index A a p₀) := witness_exists A 𝒟 hOld hcount a p₀ φ s hTotal hBranches i
  refine ⟨entry_forces_exists A 𝒟 hOld hcount a p₀ φ s hTotal,⟨fun i => Classical.choose (hw i),
    fun i => Classical.choose_spec (hw i)⟩,?_,?_⟩
  · intro w b hw hb
    have hc := replacement_collection A 𝒟 hOld G hG a b p₀ hp₀ φ s w hw hb
    exact ⟨hc,collection_image A G a b φ s hc⟩
  · rintro ⟨w,b,hw,hb⟩
    have hc := replacement_collection A 𝒟 hOld G hG a b p₀ hp₀ φ s w hw hb
    have hmem : value A G b ∈ Extension A G := ZFSet.mem_range_self (f := value A G) b
    exact ⟨⟨value A G b,hmem,hc⟩,fun hFun => collection_image A G a b φ s hc hFun ▸ hmem⟩

end MathLibrary.Logic.ForcingReplacement
