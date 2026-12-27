import MathLibrary.Logic.FiniteLevyReflection
import Mathlib.Tactic.DeriveCountable
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Set.Countable

namespace MathLibrary.Logic.ConstructibleInitialStages

open ZFSet Ordinal Cardinal Order Set
open MathLibrary.Logic.FiniteLevyReflection
universe u

/-- Codes for a formula with one distinguished element and finitely many
parameters, all chosen as genuine elements of M. -/
abbrev DefCode (M : ZFSet.{u}) := Σ n : ℕ, Formula (n+1) × (Fin n → M)

/-- Interpret a code using only M as quantifier domain, and actual parameters. -/
noncomputable def definedSubset (M : ZFSet.{u}) (c : DefCode M) : ZFSet.{u} :=
  M.sep (fun z => Relative M c.2.1 (Fin.cons z (fun i => (c.2.2 i).1)))

/-- The actual ZFSet of definable subsets of M, with parameters from M only. -/
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  M.powerset.sep (fun X => ∃ c : DefCode M, X = definedSubset M c)

private theorem def_subset_powerset (M : ZFSet.{u}) : Def M ⊆ M.powerset := ZFSet.sep_subset

private theorem mem_Def_iff {M X : ZFSet.{u}} : X ∈ Def M ↔ ∃ c : DefCode M, X = definedSubset M c := by
  constructor
  · exact fun h => (ZFSet.mem_sep.mp h).2
  · rintro ⟨c,rfl⟩
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, c, rfl⟩

/-- A countable syntax code erasing the finite-context bounds but retaining all
actual indices, connectives and binders. -/
private inductive Raw where
  | equal : ℕ → ℕ → Raw
  | member : ℕ → ℕ → Raw
  | neg : Raw → Raw
  | conj : Raw → Raw → Raw
  | ex : Raw → Raw
  deriving Countable

private def raw : {n : ℕ} → Formula n → Raw
  | _, .equal i j => .equal i.1 j.1
  | _, .member i j => .member i.1 j.1
  | _, .neg p => .neg (raw p)
  | _, .conj p q => .conj (raw p) (raw q)
  | _, .ex p => .ex (raw p)

private theorem raw_injective (n : ℕ) : Function.Injective (raw : Formula n → Raw) := by
  intro p q h
  induction p with
  | equal i j =>
    cases q <;> simp [raw] at h
    case equal i' j' => exact congrArg₂ Formula.equal (Fin.ext h.1) (Fin.ext h.2)
  | member i j =>
    cases q <;> simp [raw] at h
    case member i' j' => exact congrArg₂ Formula.member (Fin.ext h.1) (Fin.ext h.2)
  | neg p ih =>
    cases q <;> simp [raw] at h
    case neg q => exact congrArg Formula.neg (ih h)
  | conj p r ihp ihr =>
    cases q <;> simp [raw] at h
    case conj p' q' => exact congrArg₂ Formula.conj (ihp h.1) (ihr h.2)
  | ex p ih =>
    cases q <;> simp [raw] at h
    case ex q => exact congrArg Formula.ex (ih h)

private theorem formula_countable (n : ℕ) : Countable (Formula n) := (raw_injective n).countable

private def falseF {n : ℕ} : Formula (n+1) := .neg (.equal 0 0)
private def orF {n : ℕ} (p q : Formula n) : Formula n := .neg (.conj (.neg p) (.neg q))

private theorem realize_orF (M : ZFSet.{u}) {n : ℕ} (p q : Formula n) (s : Fin n → ZFSet.{u}) :
    Relative M (orF p q) s ↔ Relative M p s ∨ Relative M q s := by
  classical
  change ¬ (¬ Relative M p s ∧ ¬ Relative M q s) ↔ Relative M p s ∨ Relative M q s
  tauto

/-- Formula selecting a finite (possibly empty) list of parameter positions. -/
private def selectList {n : ℕ} (l : List (Fin n)) : Formula (n+1) :=
  l.foldr (fun i p => orF (.equal 0 i.succ) p) falseF

private theorem realize_selectList (M : ZFSet.{u}) {n : ℕ} (l : List (Fin n))
    (s : Fin n → ZFSet.{u}) (z : ZFSet.{u}) :
    Relative M (selectList l) (Fin.cons z s) ↔ ∃ i ∈ l, z = s i := by
  induction l with
  | nil => simp [selectList, falseF, Realize]
  | cons i l ih =>
    change Relative M (orF (.equal 0 i.succ) (selectList l)) (Fin.cons z s) ↔ _
    rw [realize_orF, ih]
    change (z = s i ∨ ∃ j ∈ l, z = s j) ↔ ∃ j ∈ i :: l, z = s j
    simp only [List.mem_cons]
    constructor
    · rintro (he | ⟨j,hj,hz⟩)
      · exact ⟨i,Or.inl rfl,he⟩
      · exact ⟨j,Or.inr hj,hz⟩
    · rintro ⟨j, (rfl | hj), hz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j,hj,hz⟩

private theorem def_eq_powerset_of_finite (M : ZFSet.{u}) [Finite M] : Def M = M.powerset := by
  classical
  apply ZFSet.ext
  intro X
  constructor
  · exact fun h => def_subset_powerset M h
  · intro hX
    have hsub : X ⊆ M := ZFSet.mem_powerset.mp hX
    letI : Finite X := Finite.of_injective (fun x : X => (⟨x.1,hsub x.2⟩ : M))
      (fun _ _ h => Subtype.ext (congrArg (fun y : M => y.1) h))
    letI : Fintype X := Fintype.ofFinite X
    let n := Fintype.card X
    let e : Fin n ≃ X := (Fintype.equivFin X).symm
    let s (i : Fin n) : M := ⟨(e i).1,hsub (e i).2⟩
    let l : List (Fin n) := List.ofFn id
    let c : DefCode M := ⟨n,selectList l,s⟩
    apply mem_Def_iff.mpr
    refine ⟨c, ?_⟩
    apply ZFSet.ext
    intro z
    rw [definedSubset, ZFSet.mem_sep]
    change z ∈ X ↔ z ∈ M ∧ Relative M (selectList l) (Fin.cons z (fun i => (s i).1))
    rw [realize_selectList]
    constructor
    · intro hz
      let i := e.symm ⟨z,hz⟩
      refine ⟨hsub hz,i, List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
      change z = (e (e.symm ⟨z,hz⟩)).1
      rw [Equiv.apply_symm_apply]
    · rintro ⟨_,i,_,he⟩
      exact he.symm ▸ (e i).2

/-- The finite constructible levels, by the actual definability recursion. -/
noncomputable def constructible_finite : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => Def (constructible_finite n)

/-- The first limit constructible level. -/
noncomputable def constructible_omega : ZFSet.{u} := ⋃ n : ℕ, constructible_finite n
/-- The first successor after the limit, taking definable subsets. -/
noncomputable def constructible_omega_succ : ZFSet.{u} := Def constructible_omega

private theorem finite_vonNeumann_nat (n : ℕ) : Finite (vonNeumann (n : Ordinal.{u})) := by
  rw [← Cardinal.lt_aleph0_iff_finite, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
    Cardinal.preBeth_nat, Cardinal.lift_natCast]
  exact Cardinal.natCast_lt_aleph0

private theorem finite_stages (n : ℕ) : constructible_finite n = vonNeumann (n : Ordinal.{u}) := by
  induction n with
  | zero => simp [constructible_finite]
  | succ n ih =>
    rw [constructible_finite, ih]
    letI : Finite (vonNeumann (n : Ordinal.{u})) := finite_vonNeumann_nat n
    rw [def_eq_powerset_of_finite]
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, ZFSet.vonNeumann_succ]

private theorem omega_stage : constructible_omega = vonNeumann (Ordinal.omega0 : Ordinal.{u}) := by
  apply ZFSet.ext
  intro x
  rw [constructible_omega, ZFSet.mem_iUnion, vonNeumann_of_isSuccPrelimit Ordinal.isSuccLimit_omega0.isSuccPrelimit,
    ZFSet.mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩, finite_stages n ▸ hn⟩
  · rintro ⟨o,ho⟩
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp o.2
    exact ⟨n, by rw [finite_stages, ← hn]; exact ho⟩

private theorem countable_Vomega : Countable (vonNeumann (Ordinal.omega0 : Ordinal.{u})) := by
  rw [← Cardinal.mk_le_aleph0_iff, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
    Cardinal.preBeth_omega, Cardinal.lift_aleph0]

private theorem countable_Def (M : ZFSet.{u}) [Countable M] : Countable (Def M) := by
  letI (n : ℕ) : Countable (Formula n) := formula_countable n
  haveI : Countable (DefCode M) := inferInstance
  let f (c : DefCode M) : Def M := ⟨definedSubset M c,mem_Def_iff.mpr ⟨c,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro X
    obtain ⟨c,hc⟩ := mem_Def_iff.mp X.2
    exact ⟨c, Subtype.ext hc.symm⟩
  exact hf.countable

/-- Math Workspace anchor: h-80cf48624e38bf3f
The finite stages and the first limit stage of the constructible
hierarchy coincide with V; the following successor is a proper subset. -/
theorem first_strict_difference :
    (∀ n : ℕ, constructible_finite n = vonNeumann (n : Ordinal.{u})) ∧
    constructible_omega = vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∧
    constructible_omega_succ ⊂ vonNeumann (succ (Ordinal.omega0 : Ordinal.{u})) := by
  refine ⟨finite_stages,omega_stage, ?_⟩
  rw [constructible_omega_succ, omega_stage, vonNeumann_succ]
  apply lt_of_le_of_ne (def_subset_powerset _)
  intro he
  let M := vonNeumann (Ordinal.omega0 : Ordinal.{u})
  letI : Countable M := countable_Vomega
  have h : Countable (Def M) := countable_Def M
  have hcard : (Def M).card ≤ ℵ₀ := by
    rw [← Cardinal.lift_le.{u+1}, ← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
    exact Cardinal.mk_le_aleph0_iff.mpr h
  have hc : M.card = ℵ₀ := by simp [M, ZFSet.card_vonNeumann, Cardinal.preBeth_omega]
  rw [he, ZFSet.card_powerset, hc] at hcard
  exact (Cardinal.cantor (ℵ₀ : Cardinal.{u})).not_ge hcard

end MathLibrary.Logic.ConstructibleInitialStages
