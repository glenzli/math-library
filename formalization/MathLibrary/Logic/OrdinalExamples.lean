import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Data.Sum.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.OrdinalExamples

open Ordinal Order Set
universe u

abbrev Points := ℕ × Fin 2

def firstLex (x y : Points) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
def secondLex (x y : Points) : Prop := x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1)

/-- Number the actual two-element rows consecutively. -/
def rowEquiv : Points ≃ ℕ where
  toFun p := 2*p.1+p.2.val
  invFun n := (n/2,⟨n%2,Nat.mod_lt n (by decide)⟩)
  left_inv p := by
    rcases p with ⟨n,i⟩
    have hi := i.2
    apply Prod.ext
    · change (2*n+i.val)/2 = n
      omega
    · apply Fin.ext
      change (2*n+i.val)%2 = i.val
      omega
  right_inv n := by
    change 2*(n/2)+n%2=n
    omega

def rowIso : firstLex ≃r ((· < ·) : ℕ → ℕ → Prop) where
  toEquiv := rowEquiv
  map_rel_iff' := by
    rintro ⟨n,i⟩ ⟨m,j⟩
    have hi := i.2
    have hj := j.2
    change 2*n+i.val < 2*m+j.val ↔ n < m ∨ n=m ∧ i.val < j.val
    omega

/-- The other order is the actual Sum.Lex of two copies of naturals. -/
def columnEquiv : Points ≃ ℕ ⊕ ℕ where
  toFun p := if p.2.val = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun
    | Sum.inl n => (n,0)
    | Sum.inr n => (n,1)
  left_inv p := by
    rcases p with ⟨n,i⟩
    fin_cases i <;> rfl
  right_inv s := by cases s <;> rfl

def columnIso : secondLex ≃r Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℕ → ℕ → Prop) where
  toEquiv := columnEquiv
  map_rel_iff' := by
    rintro ⟨n,i⟩ ⟨m,j⟩
    fin_cases i <;> fin_cases j
    · change Sum.Lex (· < ·) (· < ·) (Sum.inl n) (Sum.inl m) ↔
        (0 : Fin 2) < 0 ∨ (0 : Fin 2) = 0 ∧ n < m
      simp [Sum.lex_inl_inl]
    · change Sum.Lex (· < ·) (· < ·) (Sum.inl n) (Sum.inr m) ↔
        (0 : Fin 2) < 1 ∨ (0 : Fin 2) = 1 ∧ n < m
      simp [Sum.Lex.sep]
    · change Sum.Lex (· < ·) (· < ·) (Sum.inr n) (Sum.inl m) ↔
        (1 : Fin 2) < 0 ∨ (1 : Fin 2) = 0 ∧ n < m
      simp [Sum.lex_inr_inl]
    · change Sum.Lex (· < ·) (· < ·) (Sum.inr n) (Sum.inr m) ↔
        (1 : Fin 2) < 1 ∨ (1 : Fin 2) = 1 ∧ n < m
      simp [Sum.lex_inr_inr]

instance firstLexWellOrder : IsWellOrder Points firstLex := rowIso.toRelEmbedding.isWellOrder
instance secondLexWellOrder : IsWellOrder Points secondLex := columnIso.toRelEmbedding.isWellOrder

theorem row_finite_predecessors (p : Points) : Finite {q : Points // firstLex q p} := by
  apply Finite.of_injective (fun q : {q : Points // firstLex q p} =>
    (⟨rowEquiv q.1,(rowIso.map_rel_iff).mpr q.2⟩ : Fin (rowEquiv p)))
  intro x y he
  exact Subtype.ext (rowEquiv.injective (congrArg Fin.val he))

theorem column_infinite_predecessors : Infinite {q : Points // secondLex q (0,1)} := by
  apply Infinite.of_injective (fun n : ℕ => (⟨(n,0),Or.inl (by change (0 : Fin 2) < 1; decide)⟩ :
    {q : Points // secondLex q (0,1)}))
  intro n m he
  exact congrArg (fun q : {q : Points // secondLex q (0,1)} => q.1.1) he

theorem no_lex_iso_by_predecessor : ¬ Nonempty (firstLex ≃r secondLex) := by
  rintro ⟨e⟩
  let p : Points := e.symm (0,1)
  letI : Finite {q : Points // firstLex q p} := row_finite_predecessors p
  letI : Infinite {q : Points // secondLex q (0,1)} := column_infinite_predecessors
  have hfinite : Finite {q : Points // secondLex q (0,1)} := by
    apply Finite.of_injective (fun q : {q : Points // secondLex q (0,1)} =>
      (⟨e.symm q.1,(e.symm.map_rel_iff).mpr q.2⟩ : {q : Points // firstLex q p}))
    intro a b h
    exact Subtype.ext (e.symm.toEquiv.injective (congrArg Subtype.val h))
  exact hfinite.false

/-- Math Workspace anchor: h-c3b8205bcdee82b3

 Two actual order types and their distinguishable predecessor behavior. -/
theorem two_lex_orders_example :
    IsWellOrder Points firstLex ∧ IsWellOrder Points secondLex ∧
    Ordinal.type firstLex = ω ∧ Ordinal.type secondLex = ω + ω ∧
    (∀ p : Points, Finite {q : Points // firstLex q p}) ∧
    Infinite {q : Points // secondLex q (0,1)} ∧
    ¬ Nonempty (firstLex ≃r secondLex) ∧
    Ordinal.type firstLex ≠ Ordinal.type secondLex := by
  have h1 : Ordinal.type firstLex = ω :=
    rowIso.ordinal_type_eq.trans Ordinal.type_nat_lt
  have h2 : Ordinal.type secondLex = ω + ω := by
    rw [columnIso.ordinal_type_eq,Ordinal.type_sum_lex]
    exact congrArg₂ (·+·) Ordinal.type_nat_lt Ordinal.type_nat_lt
  refine ⟨firstLexWellOrder,secondLexWellOrder,h1,h2,row_finite_predecessors,column_infinite_predecessors,no_lex_iso_by_predecessor,?_⟩
  rw [h1,h2]
  exact ne_of_lt (lt_add_of_pos_right _ Ordinal.omega0_pos)

noncomputable def doubleRec (o : Ordinal.{u}) : Ordinal.{u} :=
  o.limitRecOn 0 (fun _ v => succ (succ v)) (fun l _ f => ⨆ b : Iio l, f b.1 b.2)

theorem doubleRec_zero : doubleRec (0 : Ordinal.{u}) = 0 := by
  rw [doubleRec,Ordinal.limitRecOn_zero]

theorem doubleRec_succ (o : Ordinal.{u}) : doubleRec (succ o) = succ (succ (doubleRec o)) := by
  rw [doubleRec,Ordinal.limitRecOn_succ,doubleRec]

theorem doubleRec_limit (o : Ordinal.{u}) (ho : IsSuccLimit o) :
    doubleRec o = ⨆ b : Iio o, doubleRec b.1 := by
  rw [doubleRec,Ordinal.limitRecOn_limit _ _ _ _ ho]
  rfl

theorem doubleRec_strict : StrictMono (doubleRec : Ordinal.{u} → Ordinal.{u}) := by
  intro a b hab
  induction b using Ordinal.limitRecOn generalizing a with
  | zero => exact (not_lt_of_ge (zero_le a) hab).elim
  | succ b ih =>
    rw [doubleRec_succ]
    have hle : a ≤ b := Order.lt_succ_iff.mp hab
    rcases hle.eq_or_lt with rfl|hlt
    · exact (Order.lt_succ _).trans (Order.lt_succ _)
    · exact (ih hlt).trans ((Order.lt_succ _).trans (Order.lt_succ _))
  | limit b hb ih =>
    rw [doubleRec_limit b hb]
    have ha := hb.succ_lt hab
    exact (ih (succ a) ha (Order.lt_succ _)).trans_le
      (Ordinal.le_iSup (fun c : Iio b => doubleRec c.1) ⟨succ a,ha⟩)

theorem doubleRec_nat (n : ℕ) : doubleRec (n : Ordinal.{u}) = ((2*n : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero => simp [doubleRec_zero]
  | succ n ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one,doubleRec_succ,ih,Order.succ_eq_add_one,Order.succ_eq_add_one]
    rw [show 2*(n+1)=2*n+2 by omega,Nat.cast_add,Nat.cast_ofNat]
    rw [add_assoc]
    norm_num

theorem doubleRec_omega : doubleRec (ω : Ordinal.{u}) = ω := by
  rw [doubleRec_limit ω Ordinal.isSuccLimit_omega0]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro a
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp a.2
    rw [hn,doubleRec_nat]
    exact (Ordinal.natCast_lt_omega0 _).le
  · apply Ordinal.omega0_le.mpr
    intro n
    have h : (n : Ordinal.{u}) ≤ ((2*n : ℕ) : Ordinal.{u}) := by
      exact_mod_cast (show n ≤ 2*n by omega)
    exact h.trans (doubleRec_nat n ▸ Ordinal.le_iSup (fun c : Iio (ω : Ordinal.{u}) => doubleRec c.1)
      ⟨n,Ordinal.natCast_lt_omega0 n⟩)

/-- The actual restricted domain from the textbook, and its recurrence rules.
Functions are total on precisely the positions smaller than omega+3. -/
abbrev Domain := Iio ((ω : Ordinal.{u})+3)

def RecRules (f : Domain.{u} → Ordinal.{u}) : Prop :=
  (∀ h : (0 : Ordinal.{u}) < ω+3, f ⟨0,h⟩ = 0) ∧
  (∀ (a : Ordinal.{u}) (h : succ a < ω+3),
    f ⟨succ a,h⟩ = succ (succ (f ⟨a,(Order.lt_succ a).trans h⟩))) ∧
  (∀ (l : Ordinal.{u}) (h : l < ω+3), IsSuccLimit l →
    f ⟨l,h⟩ = ⨆ b : Iio l, f ⟨b.1,b.2.trans h⟩)

noncomputable def restrictedRec (x : Domain.{u}) : Ordinal.{u} := doubleRec x.1

theorem restrictedRec_rules : RecRules (restrictedRec : Domain.{u} → Ordinal.{u}) := by
  exact ⟨fun _ => doubleRec_zero,fun a _ => doubleRec_succ a,fun l _ hl => doubleRec_limit l hl⟩

/-- Uniqueness on the precise bounded domain, not just existence of
a full ordinal recursion. -/
theorem restrictedRec_unique (f : Domain.{u} → Ordinal.{u}) (hf : RecRules f) :
    f = restrictedRec := by
  have he (o : Ordinal.{u}) : ∀ h : o < ω+3, f ⟨o,h⟩ = doubleRec o := by
    induction o using Ordinal.limitRecOn with
    | zero =>
      intro h
      rw [hf.1 h,doubleRec_zero]
    | succ o ih =>
      intro h
      rw [hf.2.1 o h,ih ((Order.lt_succ o).trans h),doubleRec_succ]
    | limit o ho ih =>
      intro h
      rw [hf.2.2 o h ho,doubleRec_limit o ho]
      congr 1
      funext b
      exact ih b.1 b.2 (b.2.trans h)
  funext x
  exact he x.1 x.2

theorem domain_omega : (ω : Ordinal.{u}) < ω+3 := by
  exact (lt_add_of_pos_right _ (by norm_num))
theorem domain_omega_one : (ω : Ordinal.{u})+1 < ω+3 := by
  apply (add_lt_add_iff_left _).2
  exact_mod_cast (show (1 : ℕ) < 3 by decide)
theorem domain_omega_two : (ω : Ordinal.{u})+2 < ω+3 := by
  apply (add_lt_add_iff_left _).2
  exact_mod_cast (show (2 : ℕ) < 3 by decide)

/-- Math Workspace anchor: h-2372b7d6ce039005

 Exact solution, uniqueness, strict increase, finite values and the
three requested actual positions inside omega+3. -/
theorem transfinite_recursion_example :
    RecRules (restrictedRec : Domain.{u} → Ordinal.{u}) ∧
    (∀ f : Domain.{u} → Ordinal.{u}, RecRules f → f = restrictedRec) ∧
    StrictMono (restrictedRec : Domain.{u} → Ordinal.{u}) ∧
    (∀ n : ℕ, doubleRec (n : Ordinal.{u}) = ((2*n : ℕ) : Ordinal.{u})) ∧
    restrictedRec (⟨ω,domain_omega⟩ : Domain.{u}) = ω ∧
    restrictedRec (⟨ω+1,domain_omega_one⟩ : Domain.{u}) = ω+2 ∧
    restrictedRec (⟨ω+2,domain_omega_two⟩ : Domain.{u}) = ω+4 := by
  refine ⟨restrictedRec_rules,restrictedRec_unique,fun _ _ h => doubleRec_strict h,doubleRec_nat,doubleRec_omega,?_,?_⟩
  · change doubleRec (ω+1 : Ordinal.{u}) = ω+2
    rw [← Order.succ_eq_add_one,doubleRec_succ,doubleRec_omega,Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    norm_num
  · change doubleRec (ω+2 : Ordinal.{u}) = ω+4
    have h : (ω+2 : Ordinal.{u}) = succ (succ ω) := by
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
      norm_num
    rw [h,doubleRec_succ,doubleRec_succ,doubleRec_omega]
    simp only [Order.succ_eq_add_one,add_assoc]
    norm_num

end MathLibrary.Logic.OrdinalExamples

#print axioms MathLibrary.Logic.OrdinalExamples.two_lex_orders_example
#print axioms MathLibrary.Logic.OrdinalExamples.transfinite_recursion_example
