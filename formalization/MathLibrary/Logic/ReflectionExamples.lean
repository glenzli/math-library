import MathLibrary.Logic.BoundedAbsoluteness
import MathLibrary.Logic.FiniteLevyReflection
import Mathlib.SetTheory.ZFC.Ordinal

namespace MathLibrary.Logic.ReflectionExamples

open ZFSet Ordinal Order
universe u

/-- Actual bounded syntax ∀ z∈x, z∈y with x=0, y=1, z=2. -/
def subsetF : BoundedAbsoluteness.Formula :=
  .forallIn 2 0 (by decide) (.member 2 1)

def xy (x y : ZFSet.{u}) : ℕ → ZFSet.{u} :=
  fun i => if i = 0 then x else y

theorem subset_formula_ambient (x y : ZFSet.{u}) :
    BoundedAbsoluteness.Ambient (xy x y) subsetF ↔ x ⊆ y := by
  simp [BoundedAbsoluteness.Ambient,BoundedAbsoluteness.Realize,subsetF,xy,
    ZFSet.subset_def,Function.update_of_ne]

theorem subset_formula_relative (M x y : ZFSet.{u}) :
    BoundedAbsoluteness.Relativized M (xy x y) subsetF ↔
      ∀ z ∈ M, z ∈ x → z ∈ y := by
  simp [BoundedAbsoluteness.Relativized,BoundedAbsoluteness.Realize,subsetF,xy,
    Function.update_of_ne]

/-- Math Workspace anchor: h-57c3b0e0e5ff3aa3

 The actual bounded counterexample has M={x,y}, x={{∅}}, y=∅. -/
theorem subset_absoluteness_example :
    (∀ (M x y : ZFSet.{u}), M.IsTransitive → x ∈ M → y ∈ M →
      (x ⊆ y ↔ BoundedAbsoluteness.Relativized M (xy x y) subsetF)) ∧
    let y : ZFSet.{u} := ∅
    let a : ZFSet.{u} := {y}
    let x : ZFSet.{u} := {a}
    let M : ZFSet.{u} := {x,y}
    x ∈ M ∧ y ∈ M ∧ ¬ M.IsTransitive ∧ ¬ x ⊆ y ∧
      ¬ BoundedAbsoluteness.Ambient (xy x y) subsetF ∧
      BoundedAbsoluteness.Relativized M (xy x y) subsetF := by
  constructor
  · intro M x y hM hx hy
    rw [← subset_formula_ambient]
    apply BoundedAbsoluteness.bounded_absoluteness M hM
    intro i hi
    simp [subsetF,BoundedAbsoluteness.freeVars] at hi
    rcases hi with rfl|rfl
    · simpa [xy] using hx
    · simpa [xy] using hy
  · dsimp
    have hax : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    have hxm : ({{∅}} : ZFSet.{u}) ∈ ({{{∅}},∅} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inl rfl)
    have hym : (∅ : ZFSet.{u}) ∈ ({{{∅}},∅} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    have hna : ({∅} : ZFSet.{u}) ∉ ({{{∅}},∅} : ZFSet.{u}) := by
      intro h
      rcases ZFSet.mem_pair.mp h with he|he
      · exact ZFSet.mem_irrefl _ (he.symm ▸ hax)
      · exact ZFSet.notMem_empty _ (he ▸ (ZFSet.mem_singleton.mpr rfl : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u})))
    have hnsub : ¬ ({{∅}} : ZFSet.{u}) ⊆ ∅ :=
      fun h => ZFSet.notMem_empty _ (h hax)
    refine ⟨hxm,hym,fun h => hna (h.mem_trans hax hxm),hnsub,fun h => hnsub ((subset_formula_ambient _ _).mp h),?_⟩
    apply (subset_formula_relative _ _ _).mpr
    intro z hz hx
    exact (hna ((ZFSet.mem_singleton.mp hx) ▸ hz)).elim

/-- The actual ambient witness condition, not just its relative-in-V version. -/
def PowerWitness (x z : ZFSet.{u}) : Prop := ∀ y, y ∈ z ↔ y ⊆ x

theorem power_witness_eq (x z : ZFSet.{u}) (h : PowerWitness x z) : z = x.powerset := by
  ext y
  exact (h y).trans ZFSet.mem_powerset.symm

/-- Math Workspace anchor: h-a1c9b7e2e01f8db6

 Actual unique full powerset witness with rank and sharp layer bounds. -/
theorem power_rank_example :
    (∀ x : ZFSet.{u}, ∃! z, PowerWitness x z) ∧
    (∀ (x z : ZFSet.{u}), PowerWitness x z → z.rank = succ x.rank) ∧
    (∀ (β : Ordinal.{u}) (x : ZFSet.{u}), x ∈ vonNeumann β →
      ∃ z ∈ vonNeumann (succ β), PowerWitness x z) ∧
    (∀ (β : Ordinal.{u}) (x : ZFSet.{u}), IsSuccLimit β → x ∈ vonNeumann β →
      ∃ z ∈ vonNeumann β, PowerWitness x z) ∧
    (∅ : ZFSet.{u}) ∈ vonNeumann 1 ∧
    ¬ ∃ z ∈ vonNeumann (1 : Ordinal.{u}), PowerWitness ∅ z := by
  have hpower (x : ZFSet.{u}) : PowerWitness x x.powerset := fun _ => ZFSet.mem_powerset
  refine ⟨fun x => ⟨x.powerset,hpower x,fun z h => power_witness_eq x z h⟩,?_,?_,?_,?_,?_⟩
  · intro x z hz
    rw [power_witness_eq x z hz,ZFSet.rank_powerset]
  · intro β x hx
    refine ⟨x.powerset,?_ ,hpower x⟩
    rw [mem_vonNeumann,ZFSet.rank_powerset]
    exact (Order.succ_le_of_lt (mem_vonNeumann.mp hx)).trans_lt (Order.lt_succ β)
  · intro β x hβ hx
    refine ⟨x.powerset,?_ ,hpower x⟩
    rw [mem_vonNeumann,ZFSet.rank_powerset]
    exact hβ.succ_lt (mem_vonNeumann.mp hx)
  · simp [mem_vonNeumann,ZFSet.rank_empty]
  · rintro ⟨z,hz,hw⟩
    rw [power_witness_eq _ _ hw,mem_vonNeumann,ZFSet.rank_powerset,ZFSet.rank_empty,Order.succ_eq_add_one,zero_add] at hz
    exact lt_irrefl _ hz

open MathLibrary.Logic.FiniteLevyReflection

/-- Reflection for one finite formula at every legal finite assignment. -/
def Reflects (β : Ordinal.{u}) {n : ℕ} (p : Formula n) : Prop :=
  ∀ s : Fin n → ZFSet.{u}, InLevel β s →
    (Ambient p s ↔ Relative (vonNeumann β) p s)

/-- A table contains the root and all recursively occurring subformulae,
retaining the true context length at existential binders. -/
def AllSubformulas (F : List Packed) : {n : ℕ} → Formula n → Prop
  | n, .equal i j => ⟨n,.equal i j⟩ ∈ F
  | n, .member i j => ⟨n,.member i j⟩ ∈ F
  | n, .neg p => ⟨n,.neg p⟩ ∈ F ∧ AllSubformulas F p
  | n, .conj p q => ⟨n,.conj p q⟩ ∈ F ∧ AllSubformulas F p ∧ AllSubformulas F q
  | n, .ex p => ⟨n,.ex p⟩ ∈ F ∧ AllSubformulas F p

def SubformulaClosed (F : List Packed) : Prop := ∀ p ∈ F, AllSubformulas F p.2

theorem finite_params_stage (b : ℕ → Ordinal.{u}) (hb : Monotone b) {n : ℕ}
    (s : Fin n → ZFSet.{u}) (hs : InLevel (⨆ k, b k) s) :
    ∃ m : ℕ, InLevel (b m) s := by
  classical
  have h (i : Fin n) : ∃ k : ℕ, (s i).rank < b k :=
    Ordinal.lt_iSup_iff.mp (mem_vonNeumann.mp (hs i))
  choose k hk using h
  let m := Finset.univ.sup k
  refine ⟨m, fun i => mem_vonNeumann.mpr ((hk i).trans_le (hb ?_))⟩
  exact Finset.le_sup (s := Finset.univ) (f := k) (Finset.mem_univ i)

theorem level_cons {β : Ordinal.{u}} {n : ℕ} {s : Fin n → ZFSet.{u}} {x : ZFSet.{u}}
    (hs : InLevel β s) (hx : x ∈ vonNeumann β) : InLevel β (Fin.cons x s) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hx
  · simpa using hs j

/-- A monotone sequence of already reflecting layers is closed at its supremum
for precisely the subformula-closed table it reflects. The proof retrieves
an actual witness in one earlier reflecting layer, not just a rank bound. -/
theorem reflecting_limit (b : ℕ → Ordinal.{u}) (hb : Monotone b)
    (F : List Packed) (hF : ∀ k, ∀ q ∈ F, Reflects (b k) q.2)
    {n : ℕ} (p : Formula n) (hp : AllSubformulas F p) :
    Reflects (⨆ k, b k) p := by
  induction p with
  | equal i j => intro s hs; rfl
  | member i j => intro s hs; rfl
  | neg p ih =>
    intro s hs; exact not_congr (ih hp.2 s hs)
  | conj p q ihp ihq =>
    intro s hs; exact and_congr (ihp hp.2.1 s hs) (ihq hp.2.2 s hs)
  | @ex n p ih =>
    let δ : Ordinal.{u} := ⨆ k, b k
    intro s hs
    change (∃ x, True ∧ Ambient p (Fin.cons x s)) ↔
      (∃ x, x ∈ vonNeumann δ ∧ Relative (vonNeumann δ) p (Fin.cons x s))
    constructor
    · intro h
      obtain ⟨k,hk⟩ := finite_params_stage b hb s hs
      have hr : Relative (vonNeumann (b k)) (.ex p) s := (hF k ⟨n,.ex p⟩ hp.1 s hk).mp h
      obtain ⟨x,hx,hxp⟩ := hr
      have hmem : (⟨n+1,p⟩ : Packed) ∈ F := by
        cases p with
        | equal _ _ => exact hp.2
        | member _ _ => exact hp.2
        | neg _ => exact hp.2.1
        | conj _ _ => exact hp.2.1
        | ex _ => exact hp.2.1
      have ha : Ambient p (Fin.cons x s) := (hF k ⟨n+1,p⟩ hmem _ (level_cons hk hx)).mpr hxp
      have hx' : x ∈ vonNeumann δ := vonNeumann_subset_of_le (Ordinal.le_iSup b k) hx
      exact ⟨x,hx',(ih hp.2 _ (level_cons hs hx')).mp ha⟩
    · rintro ⟨x,hx,hxp⟩
      exact ⟨x,trivial,(ih hp.2 _ (level_cons hs hx)).mpr hxp⟩

/-- Math Workspace anchor: h-b3dfce8b58399780

 Even and odd subsequences are cofinal separately. Thus each table's
witness proof uses only its own reflecting parity. -/
theorem alternating_reflection_example (b : ℕ → Ordinal.{u}) (hb : StrictMono b)
    (A B : List Packed) (hA : SubformulaClosed A) (hB : SubformulaClosed B)
    (hEven : ∀ n, ∀ p ∈ A, Reflects (b (2*n)) p.2)
    (hOdd : ∀ n, ∀ p ∈ B, Reflects (b (2*n+1)) p.2) :
    (⨆ n, b (2*n)) = (⨆ n, b n) ∧ (⨆ n, b (2*n+1)) = (⨆ n, b n) ∧
    (∀ p ∈ A, Reflects (⨆ n, b n) p.2) ∧
    (∀ p ∈ B, Reflects (⨆ n, b n) p.2) := by
  have he : (⨆ n, b (2*n)) = (⨆ n, b n) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun n => Ordinal.le_iSup b (2*n))
    · apply Ordinal.iSup_le
      intro n
      exact (hb.monotone (show n ≤ 2*n by omega)).trans (Ordinal.le_iSup (fun n => b (2*n)) n)
  have ho : (⨆ n, b (2*n+1)) = (⨆ n, b n) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun n => Ordinal.le_iSup b (2*n+1))
    · apply Ordinal.iSup_le
      intro n
      exact (hb.monotone (show n ≤ 2*n+1 by omega)).trans (Ordinal.le_iSup (fun n => b (2*n+1)) n)
  refine ⟨he,ho,?_,?_⟩
  · intro p hp
    rw [← he]
    exact reflecting_limit (fun n => b (2*n)) (fun i j h => hb.monotone (by omega))
      A hEven p.2 (hA p hp)
  · intro p hp
    rw [← ho]
    exact reflecting_limit (fun n => b (2*n+1)) (fun i j h => hb.monotone (by omega))
      B hOdd p.2 (hB p hp)

/-- The ambient intended witness predicate: actual least nonzero limit ordinal.
It uses Mathlib's exact ordinal semantics, not an assumed witness existence. -/
def FirstLimitWitness (x : ZFSet.{u}) : Prop :=
  ∃ o : Ordinal.{u}, o.toZFSet = x ∧ IsSuccLimit o ∧ ∀ a < o, ¬ IsSuccLimit a

def allF {n : ℕ} (p : Formula (n+1)) : Formula n := .neg (.ex (.neg p))
def impF {n : ℕ} (p q : Formula n) : Formula n := .neg (.conj p (.neg q))

theorem ambient_all {n : ℕ} (p : Formula (n+1)) (s : Fin n → ZFSet.{u}) :
    Ambient (allF p) s ↔ ∀ z, Ambient p (Fin.cons z s) := by
  change (¬ ∃ z, True ∧ ¬ Ambient p (Fin.cons z s)) ↔ _
  push Not
  simp

theorem ambient_imp {n : ℕ} (p q : Formula n) (s : Fin n → ZFSet.{u}) :
    Ambient (impF p q) s ↔ (Ambient p s → Ambient q s) := by
  change (¬ (Ambient p s ∧ ¬ Ambient q s)) ↔ _
  tauto

def iffF {n : ℕ} (p q : Formula n) : Formula n := .conj (impF p q) (impF q p)

theorem ambient_iff {n : ℕ} (p q : Formula n) (s : Fin n → ZFSet.{u}) :
    Ambient (iffF p q) s ↔ (Ambient p s ↔ Ambient q s) := by
  change (Ambient (impF p q) s ∧ Ambient (impF q p) s) ↔ _
  rw [ambient_imp,ambient_imp]
  tauto

/-- A literal finite formula testing the ambient powerset witness:
the context is z,x and the two quantifiers bind y,t. -/
def powerFormula : Formula 2 :=
  allF (iffF (.member 0 1) (allF (impF (.member 0 1) (.member 0 3))))

/-- Math Workspace anchor: h-a1c9b7e2e01f8db6 -/
theorem power_formula_exact (x z : ZFSet.{u}) :
    Ambient powerFormula (Fin.cons z (Fin.cons x Fin.elim0)) ↔ PowerWitness x z := by
  unfold powerFormula PowerWitness
  simp only [ambient_all,ambient_iff,ambient_imp,Realize,Fin.cons_zero,ZFSet.subset_def]
  rfl

def transitiveAt {n : ℕ} (i : Fin n) : Formula n :=
  allF (impF (.member 0 i.succ) (allF (impF (.member 0 1) (.member 0 i.succ.succ))))

def ordinalAt {n : ℕ} (i : Fin n) : Formula n :=
  .conj (transitiveAt i) (allF (impF (.member 0 i.succ) (transitiveAt 0)))

theorem ambient_transitive_at {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) :
    Ambient (transitiveAt i) s ↔ (s i).IsTransitive := by
  simp only [transitiveAt,ambient_all,ambient_imp,Realize,Fin.cons_zero,Fin.cons_succ]
  exact Iff.rfl

theorem ambient_ordinal_at {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) :
    Ambient (ordinalAt i) s ↔ (s i).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  change (Ambient (transitiveAt i) s ∧
    Ambient (allF (impF (.member 0 i.succ) (transitiveAt 0))) s) ↔ _
  simp only [ambient_transitive_at,ambient_all,ambient_imp,Realize,Fin.cons_succ,Fin.cons_zero]

def nonzeroNoMaxAt {n : ℕ} (i : Fin n) : Formula n :=
  .conj (.ex (.member 0 i.succ))
    (allF (impF (.member 0 i.succ) (.ex (.conj (.member 0 i.succ.succ) (.member 1 0)))))

theorem ambient_nonzero_noMax {n : ℕ} (i : Fin n) (s : Fin n → ZFSet.{u}) :
    Ambient (nonzeroNoMaxAt i) s ↔
    (∃ x, x ∈ s i) ∧ (∀ x ∈ s i, ∃ y ∈ s i, x ∈ y) := by
  change (Ambient (.ex (.member 0 i.succ)) s ∧
    Ambient (allF (impF (.member 0 i.succ) (.ex (.conj (.member 0 i.succ.succ) (.member 1 0))))) s) ↔ _
  simp only [ambient_all,ambient_imp,Realize,Fin.cons_zero,Fin.cons_succ,true_and]
  rfl

theorem noMax_ordinal_iff (o : Ordinal.{u}) :
    ((∃ x, x ∈ o.toZFSet) ∧ (∀ x ∈ o.toZFSet, ∃ y ∈ o.toZFSet, x ∈ y)) ↔ IsSuccLimit o := by
  rw [isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
  constructor
  · rintro ⟨⟨x,hx⟩,hn⟩
    have hne : o ≠ 0 := by
      intro he
      rw [he,Ordinal.toZFSet_zero] at hx
      exact ZFSet.notMem_empty _ hx
    refine ⟨hne,?_⟩
    intro a ha
    obtain ⟨y,hy,hay⟩ := hn a.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact (Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hay)).trans_lt hb
  · rintro ⟨hne,hl⟩
    refine ⟨⟨(0 : Ordinal.{u}).toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr (bot_lt_iff_ne_bot.mpr hne)⟩,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨(succ a).toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hl a ha),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)⟩

/-- Actual finite formula: z is an ordinal, nonempty and has no maximum,
and no member of z is a nonempty ordinal without maximum. Since members
of an ordinal are ordinal, the last test needs no second ordinal check. -/
def firstLimitFormula : Formula 1 :=
  .conj (ordinalAt 0) (.conj (nonzeroNoMaxAt 0)
    (allF (impF (.member 0 1) (.neg (nonzeroNoMaxAt 0)))))

/-- Math Workspace anchor: h-bc6c6e1457c5ba8e -/
theorem firstLimit_formula_exact (s : Fin 1 → ZFSet.{u}) :
    Ambient firstLimitFormula s ↔ FirstLimitWitness (s 0) := by
  change (Ambient (ordinalAt 0) s ∧ Ambient (nonzeroNoMaxAt 0) s ∧
    Ambient (allF (impF (.member 0 1) (.neg (nonzeroNoMaxAt 0)))) s) ↔ _
  rw [ambient_ordinal_at,ambient_nonzero_noMax,ambient_all]
  have hsmall (y : ZFSet.{u}) :
      Ambient (impF (.member 0 1) (.neg (nonzeroNoMaxAt 0))) (Fin.cons y s) ↔
      (y ∈ s 0 → ¬ ((∃ x, x ∈ y) ∧ ∀ x ∈ y, ∃ z ∈ y, x ∈ z)) := by
    rw [ambient_imp]
    change (y ∈ s 0 → ¬ Ambient (nonzeroNoMaxAt 0) (Fin.cons y s)) ↔ _
    rw [ambient_nonzero_noMax]
    rfl
  simp only [hsmall]
  constructor
  · rintro ⟨ho,hn,hm⟩
    let o := (s 0).rank
    have he : o.toZFSet = s 0 := ho.toZFSet_rank_eq
    refine ⟨o,he,(noMax_ordinal_iff o).mp (he.symm ▸ hn),?_⟩
    intro a ha hl
    exact hm a.toZFSet (he ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      ((noMax_ordinal_iff a).mpr hl)
  · rintro ⟨o,he,ho,hm⟩
    refine ⟨he ▸ ZFSet.isOrdinal_toZFSet o,he ▸ (noMax_ordinal_iff o).mpr ho,?_⟩
    intro y hy h
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (he.symm ▸ hy)
    exact hm a ha ((noMax_ordinal_iff a).mp h)

theorem omega_le_limit (a : Ordinal.{u}) (ha : IsSuccLimit a) : ω ≤ a := by
  by_contra h
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge h)
  cases n with
  | zero =>
    rw [hn,Nat.cast_zero] at ha
    exact Ordinal.not_isSuccLimit_zero ha
  | succ n =>
    rw [hn,Nat.cast_succ,← Order.succ_eq_add_one] at ha
    exact not_isSuccLimit_succ _ ha

theorem firstLimit_witness_iff (x : ZFSet.{u}) :
    FirstLimitWitness x ↔ x = (ω : Ordinal.{u}).toZFSet := by
  constructor
  · rintro ⟨o,rfl,ho,hm⟩
    have he : o = ω := le_antisymm (le_of_not_gt (fun h => hm ω h Ordinal.isSuccLimit_omega0)) (omega_le_limit o ho)
    rw [he]
  · rintro rfl
    exact ⟨ω,rfl,Ordinal.isSuccLimit_omega0,fun a ha hl => (not_le_of_gt ha) (omega_le_limit a hl)⟩

/-- Math Workspace anchor: h-bc6c6e1457c5ba8e -/
theorem least_limit_rank_example :
    (∃! x : ZFSet.{u}, FirstLimitWitness x) ∧
    (∀ x : ZFSet.{u}, FirstLimitWitness x → x.rank = ω) ∧
    (¬ ∃ x ∈ vonNeumann (ω : Ordinal.{u}), FirstLimitWitness x) ∧
    (∃ x ∈ vonNeumann (succ (ω : Ordinal.{u})), FirstLimitWitness x) ∧
    ∀ β : Ordinal.{u}, (∃ x ∈ vonNeumann β, FirstLimitWitness x) ↔ succ ω ≤ β := by
  let w : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet
  have hw : FirstLimitWitness w := (firstLimit_witness_iff _).mpr rfl
  have hr : w.rank = ω := Ordinal.rank_toZFSet _
  refine ⟨⟨w,hw,fun x hx => (firstLimit_witness_iff _).mp hx⟩,?_,?_,?_,?_⟩
  · intro x hx
    rw [(firstLimit_witness_iff _).mp hx,Ordinal.rank_toZFSet]
  · rintro ⟨x,hx,h⟩
    rw [(firstLimit_witness_iff _).mp h,mem_vonNeumann,Ordinal.rank_toZFSet] at hx
    exact lt_irrefl _ hx
  · exact ⟨w,mem_vonNeumann.mpr (hr.symm ▸ Order.lt_succ _),hw⟩
  · intro β
    constructor
    · rintro ⟨x,hx,h⟩
      rw [(firstLimit_witness_iff _).mp h,mem_vonNeumann,Ordinal.rank_toZFSet] at hx
      exact Order.succ_le_of_lt hx
    · intro h
      exact ⟨w,mem_vonNeumann.mpr (hr.symm ▸ (Order.lt_succ _).trans_le h),hw⟩

/-- Math Workspace anchor: h-bc6c6e1457c5ba8e

 The exact leastRank object from the prior reflection implementation,
evaluated at this finite syntax with no parameters. -/
theorem least_rank_formula :
    leastRank firstLimitFormula (Fin.elim0 : Fin 0 → ZFSet.{u}) = (ω : Ordinal.{u}) := by
  unfold leastRank
  have h : witnessRanks firstLimitFormula (Fin.elim0 : Fin 0 → ZFSet.{u}) =
      ({ω} : Set (Ordinal.{u})) := by
    ext r
    constructor
    · rintro ⟨x,hx,hf⟩
      have hw : FirstLimitWitness x := (firstLimit_formula_exact (Fin.cons x Fin.elim0)).mp hf
      have he := (firstLimit_witness_iff x).mp hw
      rw [he,Ordinal.rank_toZFSet] at hx
      exact Set.mem_singleton_iff.mpr hx.symm
    · rintro hr
      have he := Set.mem_singleton_iff.mp hr
      refine ⟨(ω : Ordinal.{u}).toZFSet,by rw [Ordinal.rank_toZFSet,he],?_⟩
      exact (firstLimit_formula_exact _).mpr ((firstLimit_witness_iff _).mpr rfl)
  rw [h,csInf_singleton]

def differentF : Formula 2 := .neg (.equal 0 1)
def existsDifferentF : Formula 1 := .ex differentF
def negExistsF : Formula 1 := .neg existsDifferentF
def zeroParam : Fin 1 → ZFSet.{u} := fun _ => ∅

theorem Vone : vonNeumann (1 : Ordinal.{u}) = ({∅} : ZFSet.{u}) := by
  have he : (1 : Ordinal.{u}) = succ 0 := by simp [Order.succ_eq_add_one]
  rw [he,vonNeumann_succ,vonNeumann_zero]
  ext x
  rw [ZFSet.mem_powerset,ZFSet.mem_singleton]
  exact ⟨fun h => ZFSet.ext (fun y => ⟨fun hy => h hy,fun hy => (ZFSet.notMem_empty _ hy).elim⟩),
    fun h => h.symm ▸ (fun _ hy => hy)⟩

/-- Math Workspace anchor: h-31c1a4e8511a9dc7

 The actual outer negation is true in V1 and false in the ambient domain.
Recursive witness checking detects the missed existential child. -/
theorem subformula_closure_example :
    InLevel (1 : Ordinal.{u}) (zeroParam.{u}) ∧
    Relative (vonNeumann (1 : Ordinal.{u})) negExistsF zeroParam.{u} ∧
    ¬ Ambient negExistsF zeroParam.{u} ∧
    ¬ WitnessTransfer (1 : Ordinal.{u}) 1 negExistsF ∧
    (∀ β : Ordinal.{u}, InLevel β (zeroParam.{u}) →
      WitnessTransfer β β negExistsF → ¬ Relative (vonNeumann β) negExistsF zeroParam.{u}) := by
  have hnonempty : ({∅} : ZFSet.{u}) ≠ ∅ := by
    intro h
    exact ZFSet.notMem_empty _ (h ▸ (ZFSet.mem_singleton.mpr rfl : (∅ : ZFSet.{u}) ∈ {∅}))
  have hex : ∃ x : ZFSet.{u}, Ambient differentF (Fin.cons x zeroParam.{u}) :=
    ⟨{∅},hnonempty⟩
  have hparam : InLevel (1 : Ordinal.{u}) (zeroParam.{u}) := by
    intro i
    rw [Vone]
    exact ZFSet.mem_singleton.mpr rfl
  refine ⟨hparam,?_,?_,?_,?_⟩
  · change ¬ ∃ x, x ∈ vonNeumann (1 : Ordinal.{u}) ∧ x ≠ ∅
    rw [Vone]
    rintro ⟨x,hx,hn⟩
    exact hn (ZFSet.mem_singleton.mp hx)
  · change ¬ ¬ ∃ x : ZFSet.{u}, True ∧ Ambient differentF (Fin.cons x zeroParam.{u})
    obtain ⟨x,hx⟩ := hex
    exact fun h => h ⟨x,trivial,hx⟩
  · intro h
    have h' : WitnessTransfer (1 : Ordinal.{u}) 1 existsDifferentF := h
    obtain ⟨x,hx,hn⟩ := h'.1 zeroParam.{u} hparam hex
    rw [Vone] at hx
    change x ≠ ∅ at hn
    exact hn (ZFSet.mem_singleton.mp hx)
  · intro β hs h
    have h' : WitnessTransfer β β existsDifferentF := h
    obtain ⟨x,hx,hn⟩ := h'.1 zeroParam.{u} hs hex
    intro hr
    apply hr
    exact ⟨x,hx,hn⟩

end MathLibrary.Logic.ReflectionExamples

#print axioms MathLibrary.Logic.ReflectionExamples.subset_absoluteness_example
#print axioms MathLibrary.Logic.ReflectionExamples.power_rank_example
#print axioms MathLibrary.Logic.ReflectionExamples.power_formula_exact
#print axioms MathLibrary.Logic.ReflectionExamples.alternating_reflection_example
#print axioms MathLibrary.Logic.ReflectionExamples.firstLimit_formula_exact
#print axioms MathLibrary.Logic.ReflectionExamples.least_limit_rank_example
#print axioms MathLibrary.Logic.ReflectionExamples.least_rank_formula
#print axioms MathLibrary.Logic.ReflectionExamples.subformula_closure_example
