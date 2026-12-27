import MathLibrary.Logic.AtomicForcingTruth
import MathLibrary.Logic.FiniteLevyReflection
import Mathlib.Order.Ideal

namespace MathLibrary.Logic.FullForcingTruth

open Set ZFSet
open MathLibrary.Logic.FiniteLevyReflection (Formula Realize Relative)
open MathLibrary.Logic.AtomicForcingTruth
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)

/-- Source (23.1): actual recursion on a finite formula of set theory, using
the previously recursively defined atomic relations. No semantic truth
predicate is used in the definition of forcing. -/
def Forces : {n : ℕ} → Formula n → (Fin n → N) → P → Prop
  | _, .equal i j, s, p => ForcesEq A p (s i) (s j)
  | _, .member i j, s, p => ForcesMem A p (s i) (s j)
  | _, .neg φ, s, p => ∀ q ≤ p, ¬ Forces φ s q
  | _, .conj φ ψ, s, p => Forces φ s p ∧ Forces ψ s p
  | _, .ex φ, s, p => ∀ q ≤ p, ∃ r ≤ q, ∃ τ, Forces φ (Fin.cons τ s) r

theorem stronger {n : ℕ} (φ : Formula n) (s : Fin n → N)
    {p q : P} (hqp : q ≤ p) (h : Forces A φ s p) : Forces A φ s q := by
  induction φ with
  | equal i j => exact eq_stronger A hqp h
  | member i j => exact mem_stronger A hqp h
  | neg φ _ => exact fun r hr => h r (hr.trans hqp)
  | conj φ ψ ihφ ihψ => exact ⟨ihφ s h.1,ihψ s h.2⟩
  | ex φ _ => exact fun r hr => h r (hr.trans hqp)

private theorem dense_mem {p : P} {τ σ : N}
    (h : DenseBelow p {q | ForcesMem A q τ σ}) : ForcesMem A p τ σ := by
  rw [forcesMem_iff]
  intro t ht
  obtain ⟨q,hq,hqt⟩ := h t ht
  obtain ⟨r,hr,ρ,c,hρ,hrc,he⟩ := (forcesMem_iff A q τ σ).mp hq q le_rfl
  exact ⟨r,hr.trans hqt,ρ,c,hρ,hrc,he⟩

theorem dense_sub {p : P} {τ σ : N}
    (h : DenseBelow p {q | ForcesSub A q τ σ}) : ForcesSub A p τ σ := by
  rw [forcesSub_iff]
  intro ρ r hρ t ht htr
  obtain ⟨q,hq,hqt⟩ := h t ht
  obtain ⟨v,hvq,hv⟩ := (forcesSub_iff A q τ σ).mp hq ρ r hρ q le_rfl (hqt.trans htr)
  exact ⟨v,hvq.trans hqt,hv⟩

private theorem dense_eq {p : P} {τ σ : N}
    (h : DenseBelow p {q | ForcesEq A q τ σ}) : ForcesEq A p τ σ := by
  rw [forcesEq_iff]
  constructor
  · apply dense_sub A
    intro t ht
    obtain ⟨q,hq,hqt⟩ := h t ht
    exact ⟨q,((forcesEq_iff A q τ σ).mp hq).1,hqt⟩
  · apply dense_sub A
    intro t ht
    obtain ⟨q,hq,hqt⟩ := h t ht
    exact ⟨q,((forcesEq_iff A q τ σ).mp hq).2,hqt⟩

/-- Math Workspace anchor: h-299bc6344ecbc019

Density reflection for all finite primitive formulas. The auxiliary
atomic subset relation also reflects density. -/
theorem density_reflection {n : ℕ} (φ : Formula n) (s : Fin n → N) (p : P)
    (h : DenseBelow p {q | Forces A φ s q}) : Forces A φ s p := by
  induction φ with
  | equal i j => exact dense_eq A h
  | member i j => exact dense_mem A h
  | neg φ _ =>
    intro t ht hφ
    obtain ⟨q,hq,hqt⟩ := h t ht
    exact hq q le_rfl (stronger A φ s hqt hφ)
  | conj φ ψ ihφ ihψ =>
    constructor
    · apply ihφ
      intro t ht
      obtain ⟨q,hq,hqt⟩ := h t ht
      exact ⟨q,hq.1,hqt⟩
    · apply ihψ
      intro t ht
      obtain ⟨q,hq,hqt⟩ := h t ht
      exact ⟨q,hq.2,hqt⟩
  | ex φ _ =>
    intro t ht
    obtain ⟨q,hq,hqt⟩ := h t ht
    obtain ⟨r,hr,τ,hτ⟩ := hq q le_rfl
    exact ⟨r,hr.trans hqt,τ,hτ⟩

def Decision {n} (φ : Formula n) (s : Fin n → N) : Set P :=
  {p | Forces A φ s p ∨ Forces A (.neg φ) s p}

theorem decision_dense {n} (φ : Formula n) (s : Fin n → N) :
    Dense (Decision A φ s) := by
  intro p
  by_cases he : ∃ q ≤ p, Forces A φ s q
  · obtain ⟨q,hqp,hq⟩ := he
    exact ⟨q,Or.inl hq,hqp⟩
  · exact ⟨p,Or.inr (fun q hqp hq => he ⟨q,hqp,hq⟩),le_rfl⟩

def ExistWitness {n} (p : P) (φ : Formula (n+1)) (s : Fin n → N) : Set P :=
  {q | q ≤ p ∧ ∃ τ, Forces A φ (Fin.cons τ s) q}

theorem existential_witness_dense {n} (p : P) (φ : Formula (n+1)) (s : Fin n → N)
    (h : Forces A (.ex φ) s p) : DenseBelow p (ExistWitness A p φ s) := by
  intro t ht
  obtain ⟨q,hqt,τ,hτ⟩ := h t ht
  exact ⟨q,⟨hqt.trans ht,τ,hτ⟩,hqt⟩

/-- The actual extension domain: all real values of the presented names. -/
noncomputable def Extension (G : Set P) : ZFSet.{u} :=
  ZFSet.range (value A G)

omit [Preorder P] in
theorem extension_transitive (G : Set P) : (Extension A G).IsTransitive := by
  intro x hx y hy
  obtain ⟨τ,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G τ y).mp hy
  exact ZFSet.mem_range.mpr ⟨ρ,he⟩

/-- Fixed arbitrary formulas are interpreted with the actual membership and
equality of ZFSets and quantifiers restricted to actual name values. -/
def Truth (G : Set P) {n : ℕ} (φ : Formula n) (s : Fin n → N) : Prop :=
  Relative (Extension A G) φ (fun i => value A G (s i))

omit [Preorder P] in
private theorem value_cons (G : Set P) {n : ℕ} (τ : N) (s : Fin n → N) :
    (fun i : Fin (n+1) => value A G ((Fin.cons τ s : Fin (n+1) → N) i)) = Fin.cons (value A G τ) (fun i => value A G (s i)) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

/-- For the external proof, the old family must contain the actual required
sets for each formula, together with the previous atomic requirements.
No assertion of truth or of forcing is supplied as a premise. -/
structure OldFormulaRequirements (𝒟 : Set (Set P)) : Prop where
  atomic : OldAtomicRequirements A 𝒟
  decision : ∀ {n} (φ : Formula n) (s : Fin n → N), Decision A φ s ∈ 𝒟
  witness : ∀ {n} (p : P) (φ : Formula (n+1)) (s : Fin n → N), ExistWitness A p φ s ∈ 𝒟

/-- Actual formula truth, for every finite set-theoretic formula.
Atomic cases refer to the preceding verified theorem; formula recursion
proves the other cases, including genuine quantification over name values. -/
theorem formula_truth (𝒟 : Set (Set P)) (G : Set P)
    (hG : Generic 𝒟 G) (hOld : OldFormulaRequirements A 𝒟)
    {n : ℕ} (φ : Formula n) (s : Fin n → N) :
    Truth A G φ s ↔ ∃ p ∈ G, Forces A φ s p := by
  induction φ with
  | equal i j =>
    exact (atomic_truth A 𝒟 G hG hOld.atomic (s i) (s j)).2.2
  | member i j =>
    exact (atomic_truth A 𝒟 G hG hOld.atomic (s i) (s j)).1
  | conj φ ψ ihφ ihψ =>
    change (Truth A G φ s ∧ Truth A G ψ s) ↔ ∃ p ∈ G, Forces A φ s p ∧ Forces A ψ s p
    constructor
    · rintro ⟨hφ,hψ⟩
      obtain ⟨p,hp,hfp⟩ := (ihφ s).mp hφ
      obtain ⟨q,hq,hfq⟩ := (ihψ s).mp hψ
      obtain ⟨r,hr,hrp,hrq⟩ := hG.1.directed hp hq
      exact ⟨r,hr,stronger A φ s hrp hfp,stronger A ψ s hrq hfq⟩
    · rintro ⟨p,hp,hφ,hψ⟩
      exact ⟨(ihφ s).mpr ⟨p,hp,hφ⟩,(ihψ s).mpr ⟨p,hp,hψ⟩⟩
  | neg φ ih =>
    change (¬ Truth A G φ s) ↔ ∃ p ∈ G, Forces A (.neg φ) s p
    constructor
    · intro h
      obtain ⟨p,hp,hD⟩ := hG.2 (Decision A φ s) (hOld.decision φ s) (decision_dense A φ s)
      rcases hD with hφ | hn
      · exact False.elim (h ((ih s).mpr ⟨p,hp,hφ⟩))
      · exact ⟨p,hp,hn⟩
    · rintro ⟨p,hp,hpneg⟩ hφ
      obtain ⟨q,hq,hqφ⟩ := (ih s).mp hφ
      obtain ⟨r,_,hrp,hrq⟩ := hG.1.directed hp hq
      exact hpneg r hrp (stronger A φ s hrq hqφ)
  | ex φ ih =>
    change (∃ x ∈ Extension A G, Relative (Extension A G) φ (Fin.cons x (fun i => value A G (s i)))) ↔
      ∃ p ∈ G, Forces A (.ex φ) s p
    constructor
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨τ,rfl⟩ := ZFSet.mem_range.mp hx
      have ht : Truth A G φ (Fin.cons τ s) := by
        unfold Truth
        rw [value_cons]
        exact hφ
      obtain ⟨p,hp,hpφ⟩ := (ih (Fin.cons τ s)).mp ht
      refine ⟨p,hp,?_⟩
      intro q hqp
      exact ⟨q,le_rfl,τ,stronger A φ (Fin.cons τ s) hqp hpφ⟩
    · rintro ⟨p,hp,hex⟩
      obtain ⟨q,hq,_,τ,hτ⟩ := local_meet hG hOld.atomic.localClosure hp
        (hOld.witness p φ s) (existential_witness_dense A p φ s hex)
      have ht := (ih (Fin.cons τ s)).mpr ⟨q,hq,hτ⟩
      refine ⟨value A G τ,ZFSet.mem_range_self (f := value A G) τ,?_⟩
      unfold Truth at ht
      rw [value_cons] at ht
      exact ht

/-- Direct reuse of Mathlib's Rasiowa–Sikorski ideal of cofinal sets, on the
order dual, for an actually externally countable old requirement family. -/
theorem generic_through (𝒟 : Set (Set P)) (hcount : 𝒟.Countable) (p : P) :
    ∃ G : Set P, p ∈ G ∧ Generic 𝒟 G := by
  let F : Set (Set P) := {D ∈ 𝒟 | Dense D}
  letI : Encodable F := (hcount.mono (show F ⊆ 𝒟 from fun _ h => h.1)).toEncodable
  let C : F → Order.Cofinal Pᵒᵈ := fun D => ⟨D.1,D.2.2⟩
  let J := Order.idealOfCofinals (P := Pᵒᵈ) (OrderDual.toDual p) C
  let G : Set P := (J : Set Pᵒᵈ)
  refine ⟨G,Order.mem_idealOfCofinals (OrderDual.toDual p) C,⟨?_,?_⟩⟩
  · refine ⟨J.nonempty,?_,?_⟩
    · intro p q hq hqp
      exact J.lower hqp hq
    · intro p q hp hq
      exact J.directed p hp q hq
  · intro D hD hd
    obtain ⟨q,hqD,hqJ⟩ := Order.cofinal_meets_idealOfCofinals (OrderDual.toDual p) C ⟨D,hD,hd⟩
    exact ⟨q,hqJ,hqD⟩

private theorem forcing_semantics (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟)
    (hcount : 𝒟.Countable) {n : ℕ} (φ : Formula n) (s : Fin n → N) (p : P) :
    Forces A φ s p ↔ ∀ G, Generic 𝒟 G → p ∈ G → Truth A G φ s := by
  constructor
  · intro h G hG hp
    exact (formula_truth A 𝒟 G hG hOld φ s).mpr ⟨p,hp,h⟩
  · intro h
    by_contra hn
    have hd : ¬ DenseBelow p {q | Forces A φ s q} := fun hd => hn (density_reflection A φ s p hd)
    unfold DenseBelow at hd
    push Not at hd
    obtain ⟨q,hqp,hneg⟩ := hd
    obtain ⟨G,hq,hG⟩ := generic_through 𝒟 hcount q
    have hp : p ∈ G := hG.1.weakClosed hq hqp
    have hpos := h G hG hp
    have hfneg : Forces A (.neg φ) s q := by
      intro r hr hf
      exact hneg r hf hr
    have hnt := (formula_truth A 𝒟 G hG hOld (.neg φ) s).mpr ⟨q,hq,hfneg⟩
    exact hnt hpos

/-- Math Workspace anchor: h-b8bd4feb299f39a4

Both the arbitrary fixed-formula truth lemma and the external semantic
characterization by every generic containing p. Countability is used only
for the latter characterization's countergeneric; Mathlib supplies the
Rasiowa–Sikorski construction. -/
theorem full_truth_and_semantics (𝒟 : Set (Set P)) (hOld : OldFormulaRequirements A 𝒟) :
    (∀ G, Generic 𝒟 G → ∀ {n : ℕ} (φ : Formula n) (s : Fin n → N),
        Truth A G φ s ↔ ∃ p ∈ G, Forces A φ s p) ∧
    (𝒟.Countable → ∀ {n : ℕ} (φ : Formula n) (s : Fin n → N) (p : P),
        Forces A φ s p ↔ ∀ G, Generic 𝒟 G → p ∈ G → Truth A G φ s) := by
  constructor
  · intro G hG n φ s
    exact formula_truth A 𝒟 G hG hOld φ s
  · intro hcount n φ s p
    exact forcing_semantics A 𝒟 hOld hcount φ s p

end MathLibrary.Logic.FullForcingTruth
