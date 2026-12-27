import MathLibrary.Logic.FullForcingTruth

namespace MathLibrary.Logic.ForcingSeparationPower

open Set ZFSet
open MathLibrary.Logic.FiniteLevyReflection (Formula Realize Relative)
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)

/-- The actual single bounded candidate set B_a: every entry comes from a
direct child of a and a condition extending the child's original condition. -/
def Candidates (a : N) : Set (N × P) :=
  {pr | ∃ p, (pr.1,p) ∈ A.children a ∧ pr.2 ≤ p}

/-- Actual graph of the separation name (24.1), using the preceding
recursive forcing relation, not a semantic separation result as input. -/
def SeparationChildren {n : ℕ} (a : N) (φ : Formula (n+1)) (s : Fin n → N) : Set (N × P) :=
  {pr | pr ∈ Candidates A a ∧ Forces A φ (Fin.cons pr.1 s) pr.2}

theorem separation_children_bounded {n : ℕ} (a : N) (φ : Formula (n+1)) (s : Fin n → N) :
    SeparationChildren A a φ s ⊆ Candidates A a := fun _ h => h.1

/-- True external separation of the value of a, with the formula interpreted
over the actual extension domain, not over all ambient sets. -/
noncomputable def SeparatedValue (G : Set P) {n : ℕ} (a : N)
    (φ : Formula (n+1)) (s : Fin n → N) : ZFSet.{u} :=
  (value A G a).sep
    (fun x => Relative (Extension A G) φ (Fin.cons x (fun i => value A G (s i))))

omit [Preorder P] in
private theorem truth_cons (G : Set P) {n : ℕ} (φ : Formula (n+1))
    (s : Fin n → N) (ρ : N) :
    Truth A G φ (Fin.cons ρ s) ↔
      Relative (Extension A G) φ (Fin.cons (value A G ρ) (fun i => value A G (s i))) := by
  unfold Truth
  have h : (fun i : Fin (n+1) => value A G ((Fin.cons ρ s : Fin (n+1) → N) i)) =
      Fin.cons (value A G ρ) (fun i => value A G (s i)) := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  rw [h]

/-- Any actual name with exactly the source's separation graph evaluates to
the desired relative separation subset. All semantic directions are proved. -/
theorem separation_value (𝒟 : Set (Set P)) (G : Set P)
    (hOld : OldFormulaRequirements A 𝒟) (hG : Generic 𝒟 G)
    {n : ℕ} (a b : N) (φ : Formula (n+1)) (s : Fin n → N)
    (hb : A.children b = SeparationChildren A a φ s) :
    value A G b = SeparatedValue A G a φ s := by
  apply ZFSet.ext
  intro x
  rw [SeparatedValue,ZFSet.mem_sep]
  constructor
  · intro hx
    obtain ⟨ρ,q,hρ,hq,he⟩ := (mem_value A G b x).mp hx
    rw [hb] at hρ
    obtain ⟨⟨p,hp,hqp⟩,hforce⟩ := hρ
    have hpG := hG.1.weakClosed hq hqp
    refine ⟨(mem_value A G a x).mpr ⟨ρ,p,hp,hpG,he⟩,?_⟩
    have ht := (formula_truth A 𝒟 G hG hOld φ (Fin.cons ρ s)).mpr ⟨q,hq,hforce⟩
    exact he ▸ ((truth_cons A G φ s ρ).mp ht)
  · rintro ⟨hx,hφ⟩
    obtain ⟨ρ,p,hρ,hp,he⟩ := (mem_value A G a x).mp hx
    have ht : Truth A G φ (Fin.cons ρ s) := (truth_cons A G φ s ρ).mpr (he.symm ▸ hφ)
    obtain ⟨q,hq,hforce⟩ := (formula_truth A 𝒟 G hG hOld φ (Fin.cons ρ s)).mp ht
    obtain ⟨r,hr,hrp,hrq⟩ := hG.1.directed hp hq
    have hnew : (ρ,r) ∈ A.children b := by
      rw [hb]
      exact ⟨⟨p,hρ,hrp⟩,stronger A φ (Fin.cons ρ s) hrq hforce⟩
    exact (mem_value A G b x).mpr ⟨ρ,r,hnew,hr,he⟩

/-- Every name whose actual child graph lies in the same fixed candidate
set evaluates to a subset, independently of any formula. -/
theorem candidate_value_subset (G : Set P) (hG : IsFilter G) {a b : N}
    (hb : A.children b ⊆ Candidates A a) :
    value A G b ⊆ value A G a := by
  intro x hx
  obtain ⟨ρ,q,hρ,hq,he⟩ := (mem_value A G b x).mp hx
  obtain ⟨p,hp,hqp⟩ := hb hρ
  exact (mem_value A G a x).mpr ⟨ρ,p,hp,hG.weakClosed hq hqp,he⟩

/-- Actual relative powerset: the externally real subsets which themselves
belong to the actual extension. It is not the ambient whole powerset. -/
noncomputable def InternalPower (G : Set P) (a : N) : ZFSet.{u} :=
  (value A G a).powerset.sep (fun b => b ∈ Extension A G)

/-- The membership formula used to normalize an arbitrary presented subset.
Index zero is the element, index one the name of the subset. -/
def memberFormula : Formula 2 := .member 0 1

private def paramOne (τ : N) : Fin 1 → N := fun _ => τ

omit [Preorder P] in
private theorem separated_member_eq (G : Set P) (a τ : N) :
    SeparatedValue A G a memberFormula (paramOne τ) =
      (value A G a).sep (fun x => x ∈ value A G τ) := by
  apply ZFSet.ext
  intro x
  simp [SeparatedValue,memberFormula,paramOne,Relative,Realize]

/-- Normalization: every actual presented subset of a is the value of a
name whose child graph is contained in the single fixed candidate set,
provided these exact separation-code graphs are available. -/
theorem normalized_subset (𝒟 : Set (Set P)) (G : Set P)
    (hOld : OldFormulaRequirements A 𝒟) (hG : Generic 𝒟 G)
    (a τ : N) (hsub : value A G τ ⊆ value A G a)
    (hNormalize : ∃ b : N, A.children b = SeparationChildren A a memberFormula (paramOne τ)) :
    ∃ b : N, A.children b ⊆ Candidates A a ∧ value A G b = value A G τ := by
  obtain ⟨b,hb⟩ := hNormalize
  refine ⟨b,hb.symm ▸ separation_children_bounded A a memberFormula (paramOne τ),?_⟩
  rw [separation_value A 𝒟 G hOld hG a b _ _ hb,separated_member_eq]
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sep]
  exact ⟨fun hx => hx.2,fun hx => ⟨hsub hx,hx⟩⟩

/-- The source's actual bounded candidate power-name child graph.
It ranges only over presented names whose own graphs are subsets of B_a. -/
def PowerChildren (a : N) (top : P) : Set (N × P) :=
  {pr | A.children pr.1 ⊆ Candidates A a ∧ pr.2 = top}

/-- Exact relative powerset evaluation, with the old-model graph membership
requirements made explicit. The right side uses actual internal membership,
not an externally enlarged powerset. -/
theorem internal_power_value (𝒟 : Set (Set P)) (G : Set P)
    (hOld : OldFormulaRequirements A 𝒟) (hG : Generic 𝒟 G)
    (a power : N) (top : P) (htop : top ∈ G)
    (hNormalize : ∀ τ, ∃ b : N, A.children b = SeparationChildren A a memberFormula (paramOne τ))
    (hPower : A.children power = PowerChildren A a top) :
    value A G power = InternalPower A G a := by
  apply ZFSet.ext
  intro x
  rw [InternalPower,ZFSet.mem_sep]
  constructor
  · intro hx
    obtain ⟨b,r,hb,_,he⟩ := (mem_value A G power x).mp hx
    rw [hPower] at hb
    refine ⟨ZFSet.mem_powerset.mpr ?_,ZFSet.mem_range.mpr ⟨b,he⟩⟩
    exact he ▸ candidate_value_subset A G hG.1 hb.1
  · rintro ⟨hx,hExt⟩
    obtain ⟨τ,he⟩ := ZFSet.mem_range.mp hExt
    have hsub : value A G τ ⊆ value A G a := he.symm ▸ ZFSet.mem_powerset.mp hx
    obtain ⟨b,hb,hbe⟩ := normalized_subset A 𝒟 G hOld hG a τ hsub (hNormalize τ)
    have hchild : (b,top) ∈ A.children power := by
      rw [hPower]
      exact ⟨hb,rfl⟩
    exact (mem_value A G power x).mpr ⟨b,top,hchild,htop,hbe.trans he⟩

/-- Math Workspace anchor: h-fb33ce457537618e

The separation / bounded-candidate internal-powerset construction.
The only old-code closure premises state existence of the exact graphs,
not existence of semantic subsets, total powersets, or satisfaction of ZFC.
Every candidate graph and all actual value equalities are derived here. -/
theorem separation_and_internal_power (𝒟 : Set (Set P)) (G : Set P)
    (hOld : OldFormulaRequirements A 𝒟) (hG : Generic 𝒟 G)
    (top : P) (htop : ∀ p, p ≤ top) (a : N)
    (hSep : ∀ {n} (φ : Formula (n+1)) (s : Fin n → N),
      ∃ b : N, A.children b = SeparationChildren A a φ s)
    (hPow : ∃ power : N, A.children power = PowerChildren A a top) :
    (∀ {n} (φ : Formula (n+1)) (s : Fin n → N) (b : N),
      A.children b = SeparationChildren A a φ s → value A G b = SeparatedValue A G a φ s) ∧
    (∀ {n} (φ : Formula (n+1)) (s : Fin n → N),
      SeparatedValue A G a φ s ∈ Extension A G) ∧
    (∀ τ, value A G τ ⊆ value A G a →
      ∃ b : N, A.children b ⊆ Candidates A a ∧ value A G b = value A G τ) ∧
    (∀ power : N, A.children power = PowerChildren A a top → value A G power = InternalPower A G a) ∧
    InternalPower A G a ∈ Extension A G := by
  have hNormalize : ∀ τ, ∃ b : N, A.children b = SeparationChildren A a memberFormula (paramOne τ) :=
    fun τ => hSep memberFormula (paramOne τ)
  obtain ⟨p,hp⟩ := hG.1.nonempty
  have ht : top ∈ G := hG.1.weakClosed hp (htop p)
  have hPower (power : N) (hpower : A.children power = PowerChildren A a top) :
      value A G power = InternalPower A G a :=
    internal_power_value A 𝒟 G hOld hG a power top ht hNormalize hpower
  refine ⟨?_,?_,fun τ hsub => normalized_subset A 𝒟 G hOld hG a τ hsub (hNormalize τ),hPower,?_⟩
  · intro n φ s b hb
    exact separation_value A 𝒟 G hOld hG a b φ s hb
  · intro n φ s
    obtain ⟨b,hb⟩ := hSep φ s
    exact ZFSet.mem_range.mpr ⟨b,separation_value A 𝒟 G hOld hG a b φ s hb⟩
  · obtain ⟨power,hpower⟩ := hPow
    exact ZFSet.mem_range.mpr ⟨power,hPower power hpower⟩

end MathLibrary.Logic.ForcingSeparationPower
