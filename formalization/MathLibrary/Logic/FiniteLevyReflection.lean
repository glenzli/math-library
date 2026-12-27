import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace MathLibrary.Logic.FiniteLevyReflection

open ZFSet Ordinal Order Set
universe u

/-- Finite formulas in the primitive basis ∈, =, ¬, ∧, ∃, as in the text.
The natural index is the number of available free variables, including
unused ones; an existential adds a new variable at index zero. -/
inductive Formula : ℕ → Type where
  | equal {n} : Fin n → Fin n → Formula n
  | member {n} : Fin n → Fin n → Formula n
  | neg {n} : Formula n → Formula n
  | conj {n} : Formula n → Formula n → Formula n
  | ex {n} : Formula (n+1) → Formula n

/-- Finite tables may contain formulas of different context sizes. -/
abbrev Packed := Sigma Formula

/-- External metatheoretic realization of finite formulas over actual ZFSets.
The domain parameter restricts every quantifier. -/
def Realize (D : ZFSet.{u} → Prop) : {n : ℕ} → Formula n → (Fin n → ZFSet.{u}) → Prop
  | _, .equal x y, s => s x = s y
  | _, .member x y, s => s x ∈ s y
  | _, .neg p, s => ¬ Realize D p s
  | _, .conj p q, s => Realize D p s ∧ Realize D q s
  | _, .ex p, s => ∃ x, D x ∧ Realize D p (Fin.cons x s)

abbrev Ambient {n} (p : Formula n) (s : Fin n → ZFSet.{u}) : Prop := Realize (fun _ => True) p s
abbrev Relative (M : ZFSet.{u}) {n} (p : Formula n) (s : Fin n → ZFSet.{u}) : Prop :=
  Realize (fun x => x ∈ M) p s

/-- All finitely many parameter values lie in the indicated V-level. -/
def InLevel (β : Ordinal.{u}) {n} (s : Fin n → ZFSet.{u}) : Prop :=
  ∀ i, s i ∈ vonNeumann β

private theorem inLevel_cons {β : Ordinal.{u}} {n} {s : Fin n → ZFSet.{u}} {x : ZFSet.{u}}
    (hs : InLevel β s) (hx : x ∈ vonNeumann β) : InLevel β (Fin.cons x s) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using hs j

/-- A rank is a witness rank precisely when a real witness of that rank exists. -/
def witnessRanks {n} (p : Formula (n+1)) (s : Fin n → ZFSet.{u}) : Set Ordinal.{u} :=
  {r | ∃ x : ZFSet.{u}, x.rank = r ∧ Ambient p (Fin.cons x s)}

/-- The canonical least witness rank (zero on the empty witness set).
No choice of a witness is made across the parameter tuples. -/
noncomputable def leastRank {n} (p : Formula (n+1)) (s : Fin n → ZFSet.{u}) : Ordinal.{u} :=
  sInf (witnessRanks p s)

private theorem leastRank_witness {n} (p : Formula (n+1)) (s : Fin n → ZFSet.{u})
    (h : ∃ x : ZFSet.{u}, Ambient p (Fin.cons x s)) :
    ∃ x : ZFSet.{u}, x.rank = leastRank p s ∧ Ambient p (Fin.cons x s) := by
  obtain ⟨x, hx⟩ := h
  exact csInf_mem (s := witnessRanks p s) ⟨x.rank, x, rfl, hx⟩

/-- At stage β, the bound collects all existential subformula witness ranks;
each sup is over a finite tuple of members of the actual small set Vβ. -/
noncomputable def bound (β : Ordinal.{u}) : {n : ℕ} → Formula n → Ordinal.{u}
  | _, .equal _ _ | _, .member _ _ => 0
  | _, .neg p => bound β p
  | _, .conj p q => max (bound β p) (bound β q)
  | n, .ex p => max (bound β p)
      (⨆ t : Fin n → ↥(vonNeumann β), succ (leastRank p (fun i => (t i).1)))

/-- The witness transfer condition is stated recursively for *every*
existential subformula, not merely the formula at the root. -/
def WitnessTransfer (β γ : Ordinal.{u}) : {n : ℕ} → Formula n → Prop
  | _, .equal _ _ | _, .member _ _ => True
  | _, .neg p => WitnessTransfer β γ p
  | _, .conj p q => WitnessTransfer β γ p ∧ WitnessTransfer β γ q
  | n, .ex p => (∀ s : Fin n → ZFSet.{u}, InLevel β s →
      (∃ x, Ambient p (Fin.cons x s)) →
      ∃ x ∈ vonNeumann γ, Ambient p (Fin.cons x s)) ∧ WitnessTransfer β γ p

private theorem bound_correct {β γ : Ordinal.{u}} {n : ℕ} (p : Formula n)
    (hb : bound β p ≤ γ) : WitnessTransfer β γ p := by
  induction p with
  | equal x y => trivial
  | member x y => trivial
  | neg p ih => exact ih hb
  | conj p q ihp ihq =>
    exact ⟨ihp ((le_max_left _ _).trans hb), ihq ((le_max_right _ _).trans hb)⟩
  | @ex n p ih =>
    refine ⟨?_, ih ((le_max_left _ _).trans hb)⟩
    intro s hs h
    obtain ⟨x, he, hx⟩ := leastRank_witness p s h
    let t : Fin n → ↥(vonNeumann β) := fun i => ⟨s i, hs i⟩
    have ht : succ (leastRank p s) ≤ bound β (.ex p) := by
      exact (Ordinal.le_iSup (fun t : Fin n → ↥(vonNeumann β) =>
        succ (leastRank p (fun i => (t i).1))) t).trans (le_max_right _ _)
    exact ⟨x, mem_vonNeumann.mpr (he.symm ▸ (Order.lt_succ _).trans_le (ht.trans hb)), hx⟩

noncomputable def tableBound (β : Ordinal.{u}) : List Packed → Ordinal.{u}
  | [] => 0
  | p :: ps => max (bound β p.2) (tableBound β ps)

private theorem bound_le_tableBound (β : Ordinal.{u}) (F : List Packed) (p : Packed)
    (hp : p ∈ F) : bound β p.2 ≤ tableBound β F := by
  induction F with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

private noncomputable def next (F : List Packed) (β : Ordinal.{u}) : Ordinal.{u} :=
  succ (max β (tableBound β F))

private theorem next_gt (F : List Packed) (β : Ordinal.{u}) : β < next F β :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

private theorem next_transfer (F : List Packed) (p : Packed) (hp : p ∈ F) (β : Ordinal.{u}) :
    WitnessTransfer β (next F β) p.2 := by
  apply bound_correct
  exact ((bound_le_tableBound β F p hp).trans (le_max_right _ _)).trans (Order.lt_succ _).le

private theorem params_at_stage (b : ℕ → Ordinal.{u}) (hb : Monotone b) {n : ℕ}
    (s : Fin n → ZFSet.{u}) (hs : InLevel (⨆ k, b k) s) :
    ∃ m : ℕ, InLevel (b m) s := by
  classical
  have h (i : Fin n) : ∃ k : ℕ, (s i).rank < b k :=
    Ordinal.lt_iSup_iff.mp (mem_vonNeumann.mp (hs i))
  choose k hk using h
  let m := Finset.univ.sup k
  refine ⟨m, fun i => mem_vonNeumann.mpr ((hk i).trans_le (hb ?_))⟩
  exact Finset.le_sup (s := Finset.univ) (f := k) (Finset.mem_univ i)

private theorem limit_transfer (b : ℕ → Ordinal.{u}) (hb : Monotone b) {n : ℕ} (p : Formula n)
    (h : ∀ m, WitnessTransfer (b m) (b (m+1)) p) :
    WitnessTransfer (⨆ m, b m) (⨆ m, b m) p := by
  induction p with
  | equal x y => trivial
  | member x y => trivial
  | neg p ih => exact ih h
  | conj p q ihp ihq => exact ⟨ihp (fun m => (h m).1), ihq (fun m => (h m).2)⟩
  | ex p ih =>
    refine ⟨?_, ih (fun m => (h m).2)⟩
    intro s hs he
    obtain ⟨m, hm⟩ := params_at_stage b hb s hs
    obtain ⟨x, hx, hxp⟩ := (h m).1 s hm he
    exact ⟨x, vonNeumann_subset_of_le (Ordinal.le_iSup b (m+1)) hx, hxp⟩

private theorem reflection_of_transfer {δ : Ordinal.{u}} {n : ℕ} (p : Formula n)
    (hp : WitnessTransfer δ δ p) (s : Fin n → ZFSet.{u}) (hs : InLevel δ s) :
    Ambient p s ↔ Relative (vonNeumann δ) p s := by
  induction p with
  | equal x y => rfl
  | member x y => rfl
  | neg p ih => exact not_congr (ih hp s hs)
  | conj p q ihp ihq => exact and_congr (ihp hp.1 s hs) (ihq hp.2 s hs)
  | ex p ih =>
    change (∃ x, True ∧ Ambient p (Fin.cons x s)) ↔
      (∃ x, x ∈ vonNeumann δ ∧ Relative (vonNeumann δ) p (Fin.cons x s))
    constructor
    · rintro ⟨x, _, hx⟩
      obtain ⟨y, hy, hyp⟩ := hp.1 s hs ⟨x,hx⟩
      exact ⟨y,hy,(ih hp.2 (Fin.cons y s) (inLevel_cons hs hy)).mp hyp⟩
    · rintro ⟨x,hx,hxp⟩
      exact ⟨x,trivial,(ih hp.2 (Fin.cons x s) (inLevel_cons hs hx)).mpr hxp⟩

/-- Math Workspace anchor: h-bed0879a27d79829
Finite Lévy reflection for actual ZFSets. Every finite table of formulas
has arbitrarily high reflecting stages, containing all elements of a given set. -/
theorem finite_levy_reflection (F : List Packed) (α : Ordinal.{u}) (A : ZFSet.{u}) :
    ∃ δ : Ordinal.{u}, α < δ ∧ A ⊆ vonNeumann δ ∧
      ∀ p ∈ F, ∀ s : Fin p.1 → ZFSet.{u}, InLevel δ s →
      (Ambient p.2 s ↔ Relative (vonNeumann δ) p.2 s) := by
  let b : ℕ → Ordinal.{u} := Nat.rec (succ (max α A.rank)) (fun _ β => next F β)
  have hinc (m : ℕ) : b m < b (m+1) := next_gt F (b m)
  have hb : Monotone b := (strictMono_nat_of_lt_succ hinc).monotone
  let δ := ⨆ m, b m
  have h0 : b 0 ≤ δ := Ordinal.le_iSup b 0
  refine ⟨δ, ((le_max_left α A.rank).trans_lt (Order.lt_succ _)).trans_le h0,
    subset_vonNeumann.mpr (((le_max_right α A.rank).trans_lt (Order.lt_succ _)).le.trans h0), ?_⟩
  intro p hp s hs
  exact reflection_of_transfer p.2 (limit_transfer b hb p.2 (fun m => next_transfer F p hp (b m))) s hs

end MathLibrary.Logic.FiniteLevyReflection
